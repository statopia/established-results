import AppendixB4

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Uniform external AMP count results

These are the uniform compact-interval forms of Equation (3.21) and
Theorem 1.5 of Bayati--Montanari [3] used in the proof of Lemma A.2.
-/

axiom amp_eq_3_21_count_uniform
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax)
    (ω : ℝ) (hω : 0 < ω) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
        (fun k ωs => ∀ lam ∈ Set.Icc lamMin lamMax,
          ((Finset.univ.filter (fun j : Fin (p k) =>
            (1 - a) * lam ≤ |(matVec (Xof ωs).transpose
                (yOf ωs - matVec (Xof ωs) (fam.betaHat k ωs lam))) j| ∧
            |(matVec (Xof ωs).transpose
                (yOf ωs - matVec (Xof ωs) (fam.betaHat k ωs lam))) j| < lam)).card : ℝ)
              ≤ ω * (p k : ℝ) / 4)

axiom amp_small_coefficient_count_uniform
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax)
    (ω : ℝ) (hω : 0 < ω) :
    ∃ ν0 : ℝ, 0 < ν0 ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
        (fun k ωs => ∀ lam ∈ Set.Icc lamMin lamMax,
          ((Finset.univ.filter (fun j : Fin (p k) =>
            0 < |fam.betaHat k ωs lam j| ∧
              |fam.betaHat k ωs lam j| < ν0)).card : ℝ) ≤
            ω * (p k : ℝ) / 4)

/-! ### Fixed-`λ` measurability -/

lemma measurable_betaOf_coord {n p : ℕ} (j : Fin p) :
    Measurable (fun ω : Sample n p => betaOf ω j) := by
  have hcont : Continuous (fun ω : Sample n p => betaOf ω j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) j).comp continuous_betaOf
  exact hcont.measurable

lemma measurable_vec_coord {p : ℕ} (j : Fin p) :
    Measurable (fun v : Vec p => v j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) j).measurable

lemma measurable_matVec_design {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (X : Ω → Fin n × Fin p → ℝ) (hX : Measurable X)
    (v : Ω → Vec p) (hv : Measurable v) :
    Measurable (fun ω => matVec (matOfDesign (X ω)) (v ω)) := by
  have hcoord : Measurable (fun ω => fun i : Fin n =>
      ∑ j : Fin p, X ω (i, j) * v ω j) := by
    refine measurable_pi_lambda _ ?_
    intro i
    refine Finset.measurable_fun_sum Finset.univ ?_
    intro j _
    have hXij : Measurable (fun ω => X ω (i, j)) :=
      (measurable_pi_apply (i, j)).comp hX
    exact hXij.mul ((measurable_vec_coord j).comp hv)
  have hto : Measurable (fun ω => WithLp.toLp 2 (fun i : Fin n =>
      ∑ j : Fin p, X ω (i, j) * v ω j)) :=
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hcoord
  simpa [matVec, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct] using hto

lemma measurable_matVec_transpose_design {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (X : Ω → Fin n × Fin p → ℝ) (hX : Measurable X)
    (v : Ω → Vec n) (hv : Measurable v) :
    Measurable (fun ω => matVec (matOfDesign (X ω)).transpose (v ω)) := by
  have hcoord : Measurable (fun ω => fun j : Fin p =>
      ∑ i : Fin n, X ω (i, j) * v ω i) := by
    refine measurable_pi_lambda _ ?_
    intro j
    refine Finset.measurable_fun_sum Finset.univ ?_
    intro i _
    have hXij : Measurable (fun ω => X ω (i, j)) :=
      (measurable_pi_apply (i, j)).comp hX
    exact hXij.mul ((measurable_vec_coord i).comp hv)
  have hto : Measurable (fun ω => WithLp.toLp 2 (fun j : Fin p =>
      ∑ i : Fin n, X ω (i, j) * v ω i)) :=
    (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hcoord
  simpa [matVec, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct] using hto

lemma measurable_filter_card_real {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (P : Ω → Fin p → Prop) [∀ ω j, Decidable (P ω j)]
    (hP : ∀ j, MeasurableSet {ω : Ω | P ω j}) :
    Measurable (fun ω : Ω => ((Finset.univ.filter (fun j : Fin p => P ω j)).card : ℝ)) := by
  classical
  have hcard : (fun ω : Ω => ((Finset.univ.filter (fun j : Fin p => P ω j)).card : ℝ)) =
      fun ω => ∑ j : Fin p, if P ω j then (1 : ℝ) else 0 := by
    funext ω
    rw [Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hcard]
  refine Finset.measurable_fun_sum Finset.univ ?_
  intro j _
  exact Measurable.ite (hP j) measurable_const measurable_const

lemma measurable_Vof_fixed {n p : ℕ} (est : Sample n p → ℝ → Vec p) (lam : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) :
    Measurable (fun ω : Sample n p => (Vof est ω lam : ℝ)) := by
  classical
  apply measurable_filter_card_real
  intro j
  have h1 : MeasurableSet {ω : Sample n p | est ω lam j ≠ 0} :=
    ((measurable_vec_coord j).comp hest) (measurableSet_singleton 0).compl
  have h2 : MeasurableSet {ω : Sample n p | betaOf ω j = 0} :=
    measurable_betaOf_coord j (measurableSet_singleton 0)
  exact h1.inter h2

lemma measurable_Tof_fixed {n p : ℕ} (est : Sample n p → ℝ → Vec p) (lam : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) :
    Measurable (fun ω : Sample n p => (Tof est ω lam : ℝ)) := by
  classical
  apply measurable_filter_card_real
  intro j
  have h1 : MeasurableSet {ω : Sample n p | est ω lam j ≠ 0} :=
    ((measurable_vec_coord j).comp hest) (measurableSet_singleton 0).compl
  have h2 : MeasurableSet {ω : Sample n p | betaOf ω j ≠ 0} :=
    (measurable_betaOf_coord j) (measurableSet_singleton 0).compl
  exact h1.inter h2

lemma measurable_kOf_div_p {n p : ℕ} :
    Measurable (fun ω : Sample n p => (kOf (n := n) (p := p) ω : ℝ) / (p : ℝ)) := by
  classical
  have hcard_real : Measurable (fun ω : Sample n p =>
      ((Finset.univ.filter (fun j : Fin p => betaOf ω j ≠ 0)).card : ℝ)) := by
    apply measurable_filter_card_real
    intro j
    exact (measurable_betaOf_coord j) (measurableSet_singleton 0).compl
  have hfun : (fun ω : Sample n p => (kOf (n := n) (p := p) ω : ℝ) / (p : ℝ)) =
      fun ω => ((Finset.univ.filter (fun j : Fin p => betaOf ω j ≠ 0)).card : ℝ) / (p : ℝ) := by
    funext ω
    rfl
  rw [hfun]
  exact hcard_real.div_const _

lemma measurable_transpose_residual_coord {n p : ℕ}
    (est : Sample n p → ℝ → Vec p) (lam : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) (j : Fin p) :
    Measurable (fun ω : Sample n p =>
      |(matVec (Xof ω).transpose (yOf ω - matVec (Xof ω) (est ω lam))) j|) := by
  have hXm : Measurable (fun ω : Sample n p => ω.1) := measurable_fst
  have hym : Measurable (fun ω : Sample n p => yOf ω) := continuous_yOf.measurable
  have hmat : Measurable (fun ω : Sample n p => matVec (Xof ω) (est ω lam)) := by
    have h := measurable_matVec_design (n := n) (p := p) (Ω := Sample n p)
      (fun ω => ω.1) hXm (fun ω => est ω lam) hest
    simpa [Xof, matOfDesign] using h
  have hres : Measurable (fun ω : Sample n p =>
      yOf ω - matVec (Xof ω) (est ω lam)) := hym.sub hmat
  have htrans : Measurable (fun ω : Sample n p =>
      matVec (Xof ω).transpose (yOf ω - matVec (Xof ω) (est ω lam))) := by
    have h := measurable_matVec_transpose_design (n := n) (p := p) (Ω := Sample n p)
      (fun ω => ω.1) hXm (fun ω => yOf ω - matVec (Xof ω) (est ω lam)) hres
    simpa [Xof, matOfDesign] using h
  exact ((measurable_vec_coord j).comp htrans).abs

lemma measurableSet_nearSat_fixed {n p : ℕ}
    (est : Sample n p → ℝ → Vec p) (a lam omega : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) :
    MeasurableSet {ω : Sample n p |
      ((Finset.univ.filter (fun j : Fin p =>
        (1 - a) * lam ≤ |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (est ω lam))) j| ∧
        |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (est ω lam))) j| < lam)).card : ℝ)
        ≤ omega * (p : ℝ) / 4} := by
  classical
  let P : Sample n p → Fin p → Prop := fun ω j =>
    (1 - a) * lam ≤ |(matVec (Xof ω).transpose
      (yOf ω - matVec (Xof ω) (est ω lam))) j| ∧
    |(matVec (Xof ω).transpose
      (yOf ω - matVec (Xof ω) (est ω lam))) j| < lam
  have hP : ∀ j, MeasurableSet {ω : Sample n p | P ω j} := by
    intro j
    have hres := measurable_transpose_residual_coord est lam hest j
    exact (measurableSet_le measurable_const hres).inter
      (measurableSet_lt hres measurable_const)
  exact measurableSet_le (measurable_filter_card_real P hP) measurable_const

lemma measurableSet_smallCoeff_fixed {n p : ℕ}
    (est : Sample n p → ℝ → Vec p) (lam nu0 omega : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) :
    MeasurableSet {ω : Sample n p |
      ((Finset.univ.filter (fun j : Fin p =>
        0 < |est ω lam j| ∧ |est ω lam j| < nu0)).card : ℝ)
        ≤ omega * (p : ℝ) / 4} := by
  classical
  let P : Sample n p → Fin p → Prop := fun ω j =>
    0 < |est ω lam j| ∧ |est ω lam j| < nu0
  have hP : ∀ j, MeasurableSet {ω : Sample n p | P ω j} := by
    intro j
    have hcoord : Measurable (fun ω : Sample n p => |est ω lam j|) :=
      ((measurable_vec_coord j).comp hest).abs
    exact (measurableSet_lt measurable_const hcoord).inter
      (measurableSet_lt hcoord measurable_const)
  exact measurableSet_le (measurable_filter_card_real P hP) measurable_const

lemma measurableSet_strict_kkt_fixed {n p : ℕ} (est : Sample n p → ℝ → Vec p) (lam : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) :
    MeasurableSet {ω : Sample n p | ∀ j : Fin p, est ω lam j = 0 →
      |(matVec (Xof ω).transpose (yOf ω - matVec (Xof ω) (est ω lam))) j| < lam} := by
  classical
  let P : Sample n p → Fin p → Prop := fun ω j =>
    est ω lam j = 0 →
      |(matVec (Xof ω).transpose (yOf ω - matVec (Xof ω) (est ω lam))) j| < lam
  have hP : ∀ j, MeasurableSet {ω : Sample n p | P ω j} := by
    intro j
    have hXy := measurable_transpose_residual_coord est lam hest j
    have hset : MeasurableSet {ω : Sample n p |
        est ω lam j = 0 → |(matVec (Xof ω).transpose
          (yOf ω - matVec (Xof ω) (est ω lam))) j| < lam} := by
      rw [show {ω : Sample n p | est ω lam j = 0 → |(matVec (Xof ω).transpose
          (yOf ω - matVec (Xof ω) (est ω lam))) j| < lam} =
          {ω | est ω lam j ≠ 0} ∪ {ω | |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (est ω lam))) j| < lam} by
        ext ω
        simp [imp_iff_not_or]]
      exact ((((measurable_vec_coord j).comp hest) (measurableSet_singleton 0)).compl).union
        (measurableSet_lt hXy measurable_const)
    exact hset
  change MeasurableSet {ω : Sample n p | ∀ j : Fin p, P ω j}
  have hInter : {ω : Sample n p | ∀ j : Fin p, P ω j} = ⋂ j : Fin p, {ω | P ω j} := by
    ext ω
    simp
  rw [hInter]
  exact MeasurableSet.iInter fun j => hP j

/-! ### Grid geometry -/

def gridLam (lamMin lamMax : ℝ) (m i : ℕ) : ℝ :=
  lamMin + (lamMax - lamMin) * (i : ℝ) / (m : ℝ)

lemma gridLam_sub (lamMin lamMax : ℝ) {m : ℕ} (hm : 0 < m) (i : ℕ) :
    gridLam lamMin lamMax m (i + 1) - gridLam lamMin lamMax m i =
      (lamMax - lamMin) / (m : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold gridLam
  push_cast
  field_simp [hmR]
  ring

lemma gridLam_zero (lamMin lamMax : ℝ) (m : ℕ) :
    gridLam lamMin lamMax m 0 = lamMin := by
  simp [gridLam]

lemma gridLam_last (lamMin lamMax : ℝ) {m : ℕ} (hm : 0 < m) :
    gridLam lamMin lamMax m m = lamMax := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold gridLam
  field_simp [hmR]
  ring

lemma gridLam_mem_interval (lamMin lamMax : ℝ) {m : ℕ} (hm : 0 < m)
    (hlm : lamMin ≤ lamMax) {i : ℕ} (hi : i ≤ m) :
    gridLam lamMin lamMax m i ∈ Set.Icc lamMin lamMax := by
  unfold gridLam
  rw [show (lamMax - lamMin) * (i : ℝ) / (m : ℝ) =
      (lamMax - lamMin) * ((i : ℝ) / (m : ℝ)) by ring]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hiR : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hratio0 : 0 ≤ (i : ℝ) / (m : ℝ) := div_nonneg hiR hmR.le
  have hratio1 : (i : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hmR]
    exact_mod_cast hi
  constructor
  · have hnonneg : 0 ≤ (lamMax - lamMin) * ((i : ℝ) / (m : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hlm) hratio0
    nlinarith
  · have hmul : (lamMax - lamMin) * ((i : ℝ) / (m : ℝ)) ≤
        (lamMax - lamMin) * 1 :=
      mul_le_mul_of_nonneg_left hratio1 (sub_nonneg.mpr hlm)
    nlinarith

lemma exists_grid_cell (lamMin lamMax : ℝ) {m : ℕ} (hm : 0 < m)
    (hlamLt : lamMin < lamMax) {lam : ℝ}
    (hlam : lam ∈ Set.Icc lamMin lamMax) :
    ∃ i : ℕ, i < m ∧ gridLam lamMin lamMax m i ≤ lam ∧
      lam ≤ gridLam lamMin lamMax m (i + 1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hL : 0 < lamMax - lamMin := sub_pos.mpr hlamLt
  let Δ : ℝ := (lamMax - lamMin) / (m : ℝ)
  have hΔpos : 0 < Δ := div_pos hL hmR
  let t : ℝ := (lam - lamMin) / Δ
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlam.1) hΔpos.le
  let q : ℕ := Nat.floor t
  let i : ℕ := min (m - 1) q
  have hi_lt : i < m := by
    dsimp [i]
    have hm1 : m - 1 < m := Nat.sub_lt hm (by norm_num)
    exact lt_of_le_of_lt (Nat.min_le_left _ _) hm1
  have hi_le_q : i ≤ q := Nat.min_le_right _ _
  have hq_le_t : (q : ℝ) ≤ t := Nat.floor_le ht0
  have hi_le_t : (i : ℝ) ≤ t := (Nat.cast_le.mpr hi_le_q).trans
    (by simpa [t] using hq_le_t)
  have hlower : gridLam lamMin lamMax m i ≤ lam := by
    have hmul : (i : ℝ) * Δ ≤ lam - lamMin := by
      have := (le_div_iff₀ hΔpos).mp hi_le_t
      simpa [t, Δ, mul_comm] using this
    have hratio : (i : ℝ) / (m : ℝ) * (lamMax - lamMin) = (i : ℝ) * Δ := by
      dsimp [Δ]
      ring
    unfold gridLam
    have : (lamMax - lamMin) * (i : ℝ) / (m : ℝ) ≤ lam - lamMin := by
      calc
        (lamMax - lamMin) * (i : ℝ) / (m : ℝ)
            = (i : ℝ) / (m : ℝ) * (lamMax - lamMin) := by ring
        _ = (i : ℝ) * Δ := hratio
        _ ≤ lam - lamMin := hmul
    linarith
  have hupper : lam ≤ gridLam lamMin lamMax m (i + 1) := by
    by_cases hqm : q < m
    · have hqle : q ≤ m - 1 := Nat.le_sub_one_of_lt hqm
      have hieq : i = q := le_antisymm hi_le_q (by simpa [i] using Nat.min_eq_right hqle)
      have ht_lt : t < (q : ℝ) + 1 := by
        simpa using Nat.lt_floor_add_one t
      have hsub_lt : lam - lamMin < ((q : ℝ) + 1) * Δ := by
        have := (div_lt_iff₀ hΔpos).mp ht_lt
        simpa [t, mul_comm] using this
      rw [hieq]
      have hratio : ((q : ℝ) + 1) / (m : ℝ) * (lamMax - lamMin) =
          ((q : ℝ) + 1) * Δ := by
        dsimp [Δ]
        ring
      unfold gridLam
      push_cast
      have : (lamMax - lamMin) * ((q : ℝ) + 1) / (m : ℝ) =
          ((q : ℝ) + 1) / (m : ℝ) * (lamMax - lamMin) := by ring
      have hratio' : (lamMax - lamMin) * ((q : ℝ) + 1) / (m : ℝ) =
          ((q : ℝ) + 1) * Δ := by
        rw [this]
        exact hratio
      nlinarith
    · have hqm' : m ≤ q := le_of_not_gt hqm
      have hieq : i = m - 1 := by
        dsimp [i]
        have hle : m - 1 ≤ q := le_trans (Nat.sub_le _ _) hqm'
        exact Nat.min_eq_left hle
      rw [hieq]
      have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm
      rw [hsucc, gridLam_last lamMin lamMax hm]
      exact hlam.2
  exact ⟨i, hi_lt, hlower, hupper⟩

lemma exists_grid_m {L lamMin c nu omega a δ D rc contDelta : ℝ}
    (hL : 0 < L) (hlamMin : 0 < lamMin) (hc : 0 < c) (hnu : 0 < nu)
    (homega : 0 < omega) (ha : 0 < a) (hδ : 0 < δ) (hD : 0 < D)
    (hrc : 0 < rc) (hcont : 0 < contDelta) :
    ∃ m : ℕ, 0 < m ∧
      c ^ 2 * (L / (m : ℝ)) / nu ^ 2 ≤ omega / 4 ∧
      rc < (a * lamMin * Real.sqrt δ) /
        (4 * D * c * Real.sqrt (L / (m : ℝ))) ∧
      L / (m : ℝ) < contDelta := by
  let Kden : ℝ := a * lamMin * Real.sqrt δ
  let Knum : ℝ := rc * (4 * D * c)
  have hKden : 0 < Kden := by
    dsimp [Kden]
    positivity
  have hKnum : 0 < Knum := by
    dsimp [Knum]
    positivity
  let q : ℝ := Kden / Knum
  have hq : 0 < q := div_pos hKden hKnum
  let A1 : ℝ := 4 * c ^ 2 * L / (nu ^ 2 * omega)
  let A2 : ℝ := L / contDelta
  let A3 : ℝ := L * (Knum / Kden) ^ 2
  let B : ℝ := max 1 (max A1 (max A2 A3))
  obtain ⟨m, hmB⟩ := exists_nat_gt B
  have hB1 : 1 ≤ B := le_max_left _ _
  have hmposR : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB1
    linarith
  have hmpos : 0 < m := by exact_mod_cast hmposR
  have hA1lt : A1 < (m : ℝ) := by
    have hle : A1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    exact lt_of_le_of_lt hle hmB
  have hA2lt : A2 < (m : ℝ) := by
    have hle : A2 ≤ B :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact lt_of_le_of_lt hle hmB
  have hA3lt : A3 < (m : ℝ) := by
    have hle : A3 ≤ B :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact lt_of_le_of_lt hle hmB
  have hcond1 : c ^ 2 * (L / (m : ℝ)) / nu ^ 2 ≤ omega / 4 := by
    have hcross : 4 * c ^ 2 * L < (m : ℝ) * (nu ^ 2 * omega) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < nu ^ 2 * omega)).mp hA1lt
      simpa [A1, mul_comm, mul_left_comm, mul_assoc] using this
    have hden : 0 < (m : ℝ) * nu ^ 2 := mul_pos hmposR (sq_pos_of_pos hnu)
    have hrewrite : c ^ 2 * (L / (m : ℝ)) / nu ^ 2 = (c ^ 2 * L) / ((m : ℝ) * nu ^ 2) := by
      field_simp [hmposR.ne', hnu.ne']
    rw [hrewrite]
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    nlinarith [hcross]
  have hcond3 : L / (m : ℝ) < contDelta := by
    have := (div_lt_iff₀ hcont).mp hA2lt
    have hLlt : L < (m : ℝ) * contDelta := by simpa [A2, mul_comm] using this
    exact (div_lt_iff₀ hmposR).mpr (by simpa [mul_comm] using hLlt)
  have hcond2 : rc < Kden / (4 * D * c * Real.sqrt (L / (m : ℝ))) := by
    have htmp : L < (m : ℝ) * q ^ 2 := by
      have hA3lt' : L / q ^ 2 < (m : ℝ) := by
        dsimp [q, A3]
        rw [show L / (Kden / Knum) ^ 2 = L * (Knum / Kden) ^ 2 by
          field_simp [hKden.ne', hKnum.ne']]
        exact hA3lt
      have := (div_lt_iff₀ (sq_pos_of_pos hq)).mp hA3lt'
      simpa [q, mul_comm] using this
    have hLm_lt : L / (m : ℝ) < q ^ 2 :=
      (div_lt_iff₀ hmposR).mpr (by simpa [mul_comm] using htmp)
    have hsqrt_lt_q : Real.sqrt (L / (m : ℝ)) < q := by
      have hpos : 0 ≤ L / (m : ℝ) := (div_pos hL hmposR).le
      have := Real.sqrt_lt_sqrt hpos hLm_lt
      simpa [Real.sqrt_sq hq.le] using this
    have hlt_Kden : Knum * Real.sqrt (L / (m : ℝ)) < Kden := by
      have hmul := mul_lt_mul_of_pos_left hsqrt_lt_q hKnum
      calc
        Knum * Real.sqrt (L / (m : ℝ)) < Knum * q := hmul
        _ = Kden := by
          dsimp [q]
          field_simp [hKnum.ne']
    have hdenpos : 0 < 4 * D * c * Real.sqrt (L / (m : ℝ)) := by
      have hLmpos : 0 < L / (m : ℝ) := div_pos hL hmposR
      positivity
    rw [lt_div_iff₀ hdenpos]
    have hmulrc : rc * (4 * D * c * Real.sqrt (L / (m : ℝ))) < Kden := by
      dsimp [Knum] at hlt_Kden
      nlinarith [hlt_Kden]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmulrc
  have hcond2' : rc < (a * lamMin * Real.sqrt δ) /
      (4 * D * c * Real.sqrt (L / (m : ℝ))) := by
    simpa [Kden] using hcond2
  exact ⟨m, hmpos, hcond1, hcond2', hcond3⟩

/-! ### Finite-support comparison helpers -/

lemma Vof_eq_support_filter {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) :
    Vof est ω lam =
      ((support (est ω lam)).filter (fun j : Fin p => betaOf ω j = 0)).card := by
  classical
  unfold Vof support
  rw [Finset.filter_filter]

lemma Tof_eq_support_filter {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) :
    Tof est ω lam =
      ((support (est ω lam)).filter (fun j : Fin p => betaOf ω j ≠ 0)).card := by
  classical
  unfold Tof support
  rw [Finset.filter_filter]

lemma abs_card_filter_sub_le_sdiff {α : Type*} [DecidableEq α]
    (S₁ S₂ : Finset α) (P : α → Prop) [DecidablePred P] :
    |((S₁.filter P).card : ℝ) - ((S₂.filter P).card : ℝ)| ≤
      ((S₁ \ S₂).card : ℝ) + ((S₂ \ S₁).card : ℝ) := by
  classical
  let A : Finset α := S₁.filter P
  let B : Finset α := S₂.filter P
  have hAB_sub : A \ B ⊆ S₁ \ S₂ := by
    intro x hx
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, fun h2 => hx.2 ⟨h2, hx.1.2⟩⟩
  have hBA_sub : B \ A ⊆ S₂ \ S₁ := by
    intro x hx
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, fun h2 => hx.2 ⟨h2, hx.1.2⟩⟩
  have h1nat : A.card ≤ (A \ B).card + B.card := Finset.card_le_card_sdiff_add_card
  have h1sub : (A \ B).card ≤ (S₁ \ S₂).card := Finset.card_le_card hAB_sub
  have h2nat : B.card ≤ (B \ A).card + A.card := Finset.card_le_card_sdiff_add_card
  have h2sub : (B \ A).card ≤ (S₂ \ S₁).card := Finset.card_le_card hBA_sub
  have h1real : (A.card : ℝ) - (B.card : ℝ) ≤ (S₁ \ S₂).card := by
    have h : (A.card : ℝ) ≤ ((A \ B).card : ℝ) + (B.card : ℝ) := by exact_mod_cast h1nat
    have hs := (Nat.cast_le.mpr h1sub : ((A \ B).card : ℝ) ≤ (S₁ \ S₂).card)
    linarith
  have h2real : (B.card : ℝ) - (A.card : ℝ) ≤ (S₂ \ S₁).card := by
    have h : (B.card : ℝ) ≤ ((B \ A).card : ℝ) + (A.card : ℝ) := by exact_mod_cast h2nat
    have hs := (Nat.cast_le.mpr h2sub : ((B \ A).card : ℝ) ≤ (S₂ \ S₁).card)
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma abs_Vof_sub_le_support_diff {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam₁ lam₂ : ℝ) :
    |(Vof est ω lam₁ : ℝ) - (Vof est ω lam₂ : ℝ)| ≤
      ((support (est ω lam₁) \ support (est ω lam₂)).card : ℝ) +
        ((support (est ω lam₂) \ support (est ω lam₁)).card : ℝ) := by
  rw [Vof_eq_support_filter est ω lam₁, Vof_eq_support_filter est ω lam₂]
  exact abs_card_filter_sub_le_sdiff _ _ _

lemma abs_Tof_sub_le_support_diff {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam₁ lam₂ : ℝ) :
    |(Tof est ω lam₁ : ℝ) - (Tof est ω lam₂ : ℝ)| ≤
      ((support (est ω lam₁) \ support (est ω lam₂)).card : ℝ) +
        ((support (est ω lam₂) \ support (est ω lam₁)).card : ℝ) := by
  rw [Tof_eq_support_filter est ω lam₁, Tof_eq_support_filter est ω lam₂]
  exact abs_card_filter_sub_le_sdiff _ _ _

lemma card_le_card_union_of_subset {α : Type*} [DecidableEq α]
    (A B C : Finset α) (h : A ⊆ B ∪ C) : A.card ≤ B.card + C.card :=
  le_trans (Finset.card_le_card h) (Finset.card_union_le B C)

lemma large_coord_count_le {p : ℕ} (v w : Vec p) {nu c Δ omega : ℝ}
    (hnu : 0 < nu) (hc : 0 < c) (hΔ : 0 ≤ Δ)
    (hp : 0 < (p : ℝ))
    (hB2 : ‖w - v‖ ≤ c * Real.sqrt (Δ * (p : ℝ)))
    (hm : c ^ 2 * Δ / nu ^ 2 ≤ omega / 4) :
    (((support v \ support w).filter (fun j : Fin p => nu ≤ |v j|)).card : ℝ) ≤
      omega * (p : ℝ) / 4 := by
  classical
  let T : Finset (Fin p) := (support v \ support w).filter (fun j => nu ≤ |v j|)
  have hsum : (T.card : ℝ) * nu ^ 2 ≤ ‖w - v‖ ^ 2 := by
    have hterm : ∀ j ∈ T, nu ^ 2 ≤ (w j - v j) ^ 2 := by
      intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_sdiff, support, Finset.mem_univ,
        true_and] at hj
      have hvj : v j ≠ 0 := hj.1.1
      have hwj : w j = 0 := by
        by_contra hne
        exact hj.1.2 hne
      rw [hwj, zero_sub, neg_sq]
      have habs : nu ≤ |v j| := hj.2
      have hsq : nu ^ 2 ≤ |v j| ^ 2 := by
        exact pow_le_pow_left₀ hnu.le habs 2
      simpa [sq_abs] using hsq
    have hsumT : (T.card : ℝ) * nu ^ 2 = ∑ j ∈ T, nu ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsumT]
    calc
      ∑ j ∈ T, nu ^ 2 ≤ ∑ j ∈ T, (w j - v j) ^ 2 :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ j : Fin p, (w j - v j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          (by intro j _ _; positivity)
      _ = ‖w - v‖ ^ 2 := (norm_sq_eq_sum_sq (w - v)).symm
  have hrhs_nonneg : 0 ≤ c * Real.sqrt (Δ * (p : ℝ)) := by positivity
  have hnorm_sq : ‖w - v‖ ^ 2 ≤ (c * Real.sqrt (Δ * (p : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hB2 2
  have hsqrt_sq : (Real.sqrt (Δ * (p : ℝ))) ^ 2 = Δ * (p : ℝ) :=
    Real.sq_sqrt (mul_nonneg hΔ hp.le)
  have hbound_sq : ‖w - v‖ ^ 2 ≤ c ^ 2 * Δ * (p : ℝ) := by
    calc
      ‖w - v‖ ^ 2 ≤ (c * Real.sqrt (Δ * (p : ℝ))) ^ 2 := hnorm_sq
      _ = c ^ 2 * (Real.sqrt (Δ * (p : ℝ))) ^ 2 := by ring
      _ = c ^ 2 * (Δ * (p : ℝ)) := by rw [hsqrt_sq]
      _ = c ^ 2 * Δ * (p : ℝ) := by ring
  have hnu2 : 0 < nu ^ 2 := sq_pos_of_pos hnu
  have hcad_raw : (T.card : ℝ) * nu ^ 2 ≤ c ^ 2 * Δ * (p : ℝ) :=
    hsum.trans hbound_sq
  have hcard_le : (T.card : ℝ) ≤ c ^ 2 * Δ * (p : ℝ) / nu ^ 2 := by
    rw [le_div_iff₀ hnu2]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcad_raw
  have hfrac : c ^ 2 * Δ * (p : ℝ) / nu ^ 2 ≤ omega * (p : ℝ) / 4 := by
    have hrewrite : c ^ 2 * Δ * (p : ℝ) / nu ^ 2 = (c ^ 2 * Δ / nu ^ 2) * (p : ℝ) := by ring
    rw [hrewrite]
    calc
      (c ^ 2 * Δ / nu ^ 2) * (p : ℝ) ≤ (omega / 4) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hm hp.le
      _ = omega * (p : ℝ) / 4 := by ring
  exact hcard_le.trans hfrac

/-! ### Continuity of the limiting curves -/

lemma continuous_fdInf (ν : Measure ℝ) (ε : ℝ) :
    Continuous (fun α : ℝ => fdInf ν ε α) := by
  unfold fdInf
  exact continuous_const.mul (continuous_Phi.comp continuous_neg)

lemma continuousOn_tdInf_pair {ν : Measure ℝ} [IsProbabilityMeasure ν] (ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => tdInf ν ε p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hx : ContinuousOn (fun p : ℝ × ℝ => priorXFn ν p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := continuousOn_priorXFn
  have hf : ContinuousOn (fun p : ℝ × ℝ => fdInf ν ε p.1)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (continuous_fdInf ν ε).comp continuous_fst |>.continuousOn
  unfold tdInf
  exact hx.sub hf

lemma continuousOn_amp_curves {ν : Measure ℝ} {ε δ σ : ℝ}
    (hν : IsPriorLaw ν ε)
    (F : ℝ → ℝ → ℝ × ℝ)
    (hstate : ∀ lam, 0 < lam → IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2)
    (hFcont : ∀ lam, 0 < lam → ContinuousAt (fun l => F σ l) lam)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) :
    ContinuousOn (fun lam => fdInf ν ε (F σ lam).1) (Set.Icc lamMin lamMax) ∧
      ContinuousOn (fun lam => tdInf ν ε (F σ lam).1 (F σ lam).2)
        (Set.Icc lamMin lamMax) := by
  haveI : IsProbabilityMeasure ν := hν.1
  have hFwithin : ContinuousOn (fun lam => F σ lam) (Set.Icc lamMin lamMax) := by
    intro lam hlam
    exact (hFcont lam (lt_of_lt_of_le hlamMin hlam.1)).continuousWithinAt
  have hfd : ContinuousOn (fun lam => fdInf ν ε (F σ lam).1)
      (Set.Icc lamMin lamMax) :=
    (continuous_fdInf ν ε).comp_continuousOn'
      (continuous_fst.comp_continuousOn hFwithin)
  have hmap : Set.MapsTo (fun lam => F σ lam) (Set.Icc lamMin lamMax)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    intro lam hlam
    have hpos : 0 < lam := lt_of_lt_of_le hlamMin hlam.1
    have hs := hstate lam hpos
    refine ⟨?_, hs.tau_pos⟩
    exact lt_of_le_of_lt (le_max_right _ _) hs.alpha_pos
  have htd : ContinuousOn (fun lam => tdInf ν ε (F σ lam).1 (F σ lam).2)
      (Set.Icc lamMin lamMax) :=
    (continuousOn_tdInf_pair (ν := ν) (ε := ε)).comp hFwithin hmap
  exact ⟨hfd, htd⟩

lemma exists_uniform_curve_delta {ν : Measure ℝ} {ε δ σ lamMin lamMax tol : ℝ}
    (hν : IsPriorLaw ν ε)
    (F : ℝ → ℝ → ℝ × ℝ)
    (hstate : ∀ lam, 0 < lam → IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2)
    (hFcont : ∀ lam, 0 < lam → ContinuousAt (fun l => F σ l) lam)
    (hlamMin : 0 < lamMin) (htol : 0 < tol) :
    ∃ δ > 0, ∀ x ∈ Set.Icc lamMin lamMax, ∀ y ∈ Set.Icc lamMin lamMax,
      |x - y| < δ →
        |fdInf ν ε (F σ x).1 - fdInf ν ε (F σ y).1| < tol ∧
        |tdInf ν ε (F σ x).1 (F σ x).2 -
          tdInf ν ε (F σ y).1 (F σ y).2| < tol := by
  have hcurves := continuousOn_amp_curves hν F hstate hFcont (lamMax := lamMax) hlamMin
  have hcompact : IsCompact (Set.Icc lamMin lamMax) := isCompact_Icc
  have hfdU := hcompact.uniformContinuousOn_of_continuous hcurves.1
  have htdU := hcompact.uniformContinuousOn_of_continuous hcurves.2
  rw [Metric.uniformContinuousOn_iff] at hfdU htdU
  obtain ⟨δ₁, hδ₁, hfdδ⟩ := hfdU tol htol
  obtain ⟨δ₂, hδ₂, htdδ⟩ := htdU tol htol
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro x hx y hy hxy
  have hx1 : |x - y| < δ₁ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hx2 : |x - y| < δ₂ := lt_of_lt_of_le hxy (min_le_right _ _)
  have hfd := hfdδ x hx y hy (by simpa [Real.dist_eq] using hx1)
  have htd := htdδ x hx y hy (by simpa [Real.dist_eq] using hx2)
  exact ⟨by simpa [Real.dist_eq] using hfd, by simpa [Real.dist_eq] using htd⟩

lemma measurableSet_VT_tol_fixed {n p : ℕ}
    (est : Sample n p → ℝ → Vec p) (lam tol fd td : ℝ)
    (hest : Measurable (fun ω : Sample n p => est ω lam)) :
    MeasurableSet {ω : Sample n p |
      |(Vof est ω lam : ℝ) / (p : ℝ) - fd| < tol ∧
      |(Tof est ω lam : ℝ) / (p : ℝ) - td| < tol} := by
  have hV : Measurable (fun ω : Sample n p => (Vof est ω lam : ℝ) / (p : ℝ)) :=
    (measurable_Vof_fixed est lam hest).div_const _
  have hT : Measurable (fun ω : Sample n p => (Tof est ω lam : ℝ) / (p : ℝ)) :=
    (measurable_Tof_fixed est lam hest).div_const _
  exact (measurableSet_abs_sub_lt hV fd tol).inter (measurableSet_abs_sub_lt hT td tol)

lemma tendstoProbOne_VT_tol_fixed
    {n p : ℕ → ℕ} {δ ε σ lam tol α τ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    (hstate : IsAMPState ν δ σ lam α τ)
    (htol : 0 < tol) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω =>
        |(Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) - fdInf ν ε α| < tol ∧
        |(Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
          tdInf ν ε α τ| < tol) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  obtain ⟨hVlim, hTlim⟩ := amp_fixed_lambda_limit hδ hε0 hε1 hσ hlam hnp hν fam hstate
  have hVmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      (Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) := fun k =>
    (measurable_Vof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)).div_const _
  have hTmeas : ∀ k, Measurable (fun ω : Sample (n k) (p k) =>
      (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) := fun k =>
    (measurable_Tof_fixed (fam.betaHat k) lam (fam.measurable_betaHat k lam)).div_const _
  have hVtol : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => |(Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
        fdInf ν ε α| < tol) :=
    hVlim.tendstoProbOne_lt hVmeas htol
  have hTtol : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => |(Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) -
        tdInf ν ε α τ| < tol) :=
    hTlim.tendstoProbOne_lt hTmeas htol
  exact TendstoProbOne.inter
    (fun k => measurableSet_abs_sub_lt (hVmeas k) _ _)
    (fun k => measurableSet_abs_sub_lt (hTmeas k) _ _) hVtol hTtol

lemma large_inner_count_of_opNorm {n p : ℕ} (X : Mat n p) (u : Vec n)
    {δ r c σ0 : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hσ0 : 0 ≤ σ0)
    (hnpos : 0 < n) (hnp_lt : (n : ℝ) < (δ + 1) * (p : ℝ))
    (hop : opNorm2 X ≤ σ0 + 1)
    (hr : Real.sqrt (((δ + 1) * (σ0 + 1) ^ 2) / c) + 1 < r)
    (hu : ‖u‖ = 1) :
    ((Finset.univ.filter (fun j : Fin p =>
      r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|)).card : ℝ) ≤
        c * (p : ℝ) := by
  let A : ℝ := (δ + 1) * (σ0 + 1) ^ 2
  have hδp : 0 < δ + 1 := by linarith
  have hσp : 0 < σ0 + 1 := by linarith
  have hApos : 0 < A := by dsimp [A]; positivity
  have hAcpos : 0 < A / c := div_pos hApos hc
  have hsqrt_lt : Real.sqrt (A / c) < r := by
    have : Real.sqrt (A / c) ≤ Real.sqrt (A / c) + 1 := by linarith
    exact lt_of_le_of_lt this hr
  have hrpos : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
  have hsq : (Real.sqrt (A / c)) ^ 2 < r ^ 2 :=
    pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
  rw [Real.sq_sqrt hAcpos.le] at hsq
  have hAr : A < c * r ^ 2 := by
    have := (div_lt_iff₀ hc).mp hsq
    simpa [mul_comm] using this
  have hcount := card_large_inner_le_mul X u (le_of_eq hu) hrpos hnpos
  have hop_sq : opNorm2 X ^ 2 ≤ (σ0 + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop 2
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnum : (n : ℝ) * opNorm2 X ^ 2 ≤ (n : ℝ) * (σ0 + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hop_sq hn_nonneg
  have hdiv : (n : ℝ) * opNorm2 X ^ 2 / r ^ 2 ≤
      (n : ℝ) * (σ0 + 1) ^ 2 / r ^ 2 :=
    div_le_div_of_nonneg_right hnum (sq_nonneg r)
  have hdiv2 : (n : ℝ) * (σ0 + 1) ^ 2 / r ^ 2 ≤
      ((δ + 1) * (p : ℝ)) * (σ0 + 1) ^ 2 / r ^ 2 := by
    have hsq_nonneg : 0 ≤ (σ0 + 1) ^ 2 := sq_nonneg _
    have h := mul_le_mul_of_nonneg_right hnp_lt.le hsq_nonneg
    exact div_le_div_of_nonneg_right h (sq_nonneg r)
  have hAr' : A / r ^ 2 < c := by
    rw [div_lt_iff₀ (sq_pos_of_pos hrpos)]
    linarith
  have hfinal : ((δ + 1) * (p : ℝ)) * (σ0 + 1) ^ 2 / r ^ 2 ≤ c * (p : ℝ) := by
    have heq : ((δ + 1) * (p : ℝ)) * (σ0 + 1) ^ 2 / r ^ 2 =
        (p : ℝ) * (A / r ^ 2) := by
      dsimp [A]
      field_simp [hrpos.ne']
    rw [heq]
    calc
      (p : ℝ) * (A / r ^ 2) ≤ (p : ℝ) * c :=
        mul_le_mul_of_nonneg_left hAr'.le (Nat.cast_nonneg p)
      _ = c * (p : ℝ) := by ring
  exact hcount.trans (hdiv.trans (hdiv2.trans hfinal))

lemma support_sdiff_le_small_add_large {p : ℕ} (v w : Vec p)
    {nu c Δ omega : ℝ} (hnu : 0 < nu) (hc : 0 < c) (hΔ : 0 ≤ Δ)
    (hp : 0 < (p : ℝ))
    (hB2 : ‖w - v‖ ≤ c * Real.sqrt (Δ * (p : ℝ)))
    (hm : c ^ 2 * Δ / nu ^ 2 ≤ omega / 4)
    (hsmall : ((Finset.univ.filter (fun j : Fin p =>
      0 < |v j| ∧ |v j| < nu)).card : ℝ) ≤ omega * (p : ℝ) / 4) :
    ((support v \ support w).card : ℝ) ≤ omega * (p : ℝ) / 2 := by
  classical
  let S : Finset (Fin p) := support v \ support w
  let T : Finset (Fin p) := S.filter (fun j => nu ≤ |v j|)
  let U : Finset (Fin p) := S.filter (fun j => |v j| < nu)
  have hsub : S ⊆ T ∪ U := by
    intro j hj
    simp only [T, U, Finset.mem_union, Finset.mem_filter]
    by_cases h : nu ≤ |v j|
    · exact Or.inl ⟨hj, h⟩
    · exact Or.inr ⟨hj, lt_of_not_ge h⟩
  have hcardNat : S.card ≤ T.card + U.card := card_le_card_union_of_subset S T U hsub
  have hcard : (S.card : ℝ) ≤ (T.card : ℝ) + (U.card : ℝ) := by exact_mod_cast hcardNat
  have hT : (T.card : ℝ) ≤ omega * (p : ℝ) / 4 := by
    simpa [T] using large_coord_count_le v w hnu hc hΔ hp hB2 hm
  have hU_sub : U ⊆ Finset.univ.filter (fun j : Fin p => 0 < |v j| ∧ |v j| < nu) := by
    intro j hj
    have hmemS : j ∈ S := (Finset.mem_filter.mp hj).1
    have hlt : |v j| < nu := (Finset.mem_filter.mp hj).2
    have hsupp : j ∈ support v := (Finset.mem_sdiff.mp hmemS).1
    have hvj : v j ≠ 0 := by simpa [support] using hsupp
    have habs : 0 < |v j| := abs_pos.mpr hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨habs, hlt⟩
  have hUle : (U.card : ℝ) ≤
      ((Finset.univ.filter (fun j : Fin p => 0 < |v j| ∧ |v j| < nu)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hU_sub)
  have hU : (U.card : ℝ) ≤ omega * (p : ℝ) / 4 := hUle.trans hsmall
  have hsum : omega * (p : ℝ) / 4 + omega * (p : ℝ) / 4 = omega * (p : ℝ) / 2 := by ring
  linarith

lemma r_div_sqrt_n_lt_lower {δ a lamMin D cB2 Δ r : ℝ} {n p : ℕ}
    (hδ : 0 < δ) (ha : 0 < a) (hlamMin : 0 < lamMin) (hD : 0 < D)
    (hc : 0 < cB2) (hΔ : 0 < Δ) (hp : 0 < (p : ℝ)) (hn : 0 < n)
    (hsqrtn : Real.sqrt (δ * (p : ℝ)) < 4 * Real.sqrt (n : ℝ))
    (hr : r = a * lamMin * Real.sqrt δ / (4 * D * cB2 * Real.sqrt Δ)) :
    r / Real.sqrt (n : ℝ) <
      a * lamMin / (D * cB2 * Real.sqrt (Δ * (p : ℝ))) := by
  let E : ℝ := D * cB2 * Real.sqrt Δ
  have hE : 0 < E := by dsimp [E]; positivity
  have hsqrtδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsqrtΔ : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hsqrtp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp
  have hsqrtnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsqrtδp : Real.sqrt δ * Real.sqrt (p : ℝ) = Real.sqrt (δ * (p : ℝ)) :=
    (Real.sqrt_mul hδ.le (p : ℝ)).symm
  have hlt : Real.sqrt δ * Real.sqrt (p : ℝ) < 4 * Real.sqrt (n : ℝ) := by
    rw [hsqrtδp]
    exact hsqrtn
  have hsqrtΔp : Real.sqrt (Δ * (p : ℝ)) = Real.sqrt Δ * Real.sqrt (p : ℝ) :=
    Real.sqrt_mul hΔ.le (p : ℝ)
  rw [hr, hsqrtΔp]
  have hleft : a * lamMin * Real.sqrt δ / (4 * D * cB2 * Real.sqrt Δ) /
        Real.sqrt (n : ℝ) =
      (a * lamMin * Real.sqrt δ) / (4 * E * Real.sqrt (n : ℝ)) := by
    dsimp [E]
    ring
  rw [hleft]
  have hden1 : 0 < 4 * E * Real.sqrt (n : ℝ) := by positivity
  have hden2 : 0 < E * Real.sqrt (p : ℝ) := by positivity
  have hrhs : a * lamMin / (D * cB2 * (Real.sqrt Δ * Real.sqrt (p : ℝ))) =
      (a * lamMin) / (E * Real.sqrt (p : ℝ)) := by
    dsimp [E]
    ring
  rw [hrhs]
  rw [div_lt_div_iff₀ hden1 hden2]
  have hposK : 0 < a * lamMin := mul_pos ha hlamMin
  have hkey : (a * lamMin * Real.sqrt δ) * (E * Real.sqrt (p : ℝ)) <
      (a * lamMin) * (4 * E * Real.sqrt (n : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (a * lamMin) * E)
    nlinarith [hmul]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hkey

lemma support_sdiff_le_near_add_largeInner {n p : ℕ}
    (X : Mat n p) (y : Vec n) (b bi : Vec p)
    {lam lam_i lamMin δ a omega r cB2 D Δ : ℝ}
    (hlam_i : 0 < lam_i) (hlam : 0 < lam) (hle_lam : lam_i ≤ lam)
    (homega : 0 < omega)
    (hmin_b : ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c)
    (hmin_bi : ∀ c : Vec p, lassoObj X y lam_i bi ≤ lassoObj X y lam_i c)
    (hstrict : ∀ j : Fin p, bi j = 0 →
      |(matVec X.transpose (y - matVec X bi)) j| < lam_i)
    (hnear : ((Finset.univ.filter (fun j : Fin p =>
      (1 - a) * lam_i ≤ |(matVec X.transpose (y - matVec X bi)) j| ∧
      |(matVec X.transpose (y - matVec X bi)) j| < lam_i)).card : ℝ) ≤
        omega * (p : ℝ) / 4)
    (hInner : ∀ u : Vec n, ‖u‖ = 1 →
      ((Finset.univ.filter (fun j : Fin p =>
        r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|)).card : ℝ) ≤
          omega * (p : ℝ) / 4)
    (hB2 : ‖b - bi‖ ≤ cB2 * Real.sqrt (Δ * (p : ℝ)))
    (hop : opNorm2 X ≤ D)
    (hsqrtn : Real.sqrt (δ * (p : ℝ)) < 4 * Real.sqrt (n : ℝ))
    (ha : 0 < a) (hcB2 : 0 < cB2) (hD : 0 < D) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hlamMin : 0 < lamMin) (hlamMin_le : lamMin ≤ lam_i)
    (hp : 0 < (p : ℝ)) (hn : 0 < n)
    (hr : r = a * lamMin * Real.sqrt δ / (4 * D * cB2 * Real.sqrt Δ)) :
    ((support b \ support bi).card : ℝ) ≤ omega * (p : ℝ) / 2 := by
  classical
  obtain ⟨g, hgabs, hgsign, hkkt⟩ := lasso_minimizer_kkt X y hlam hmin_b
  obtain ⟨gi, hgiabs, hgisign, hkkts⟩ := lasso_minimizer_kkt X y hlam_i hmin_bi
  let z : Vec n := matVec X (b - bi)
  let res_i : Vec p := matVec X.transpose (y - matVec X bi)
  let res_b : Vec p := matVec X.transpose (y - matVec X b)
  let S : Finset (Fin p) := support b \ support bi
  let Near : Finset (Fin p) := Finset.univ.filter (fun j : Fin p =>
    (1 - a) * lam_i ≤ |res_i j| ∧ |res_i j| < lam_i)
  let Low : Finset (Fin p) := S.filter (fun j => |gi j| < 1 - a)
  have hres_i_eq : res_i = lam_i • gi := hkkts
  have hres_b_eq : res_b = lam • g := hkkt
  have hz_eq : matVec X.transpose z = res_i - res_b := by
    have hresdiff : (y - matVec X bi) - (y - matVec X b) = z := by
      dsimp [z]
      rw [matVec_sub]
      abel
    calc
      matVec X.transpose z
          = matVec X.transpose ((y - matVec X bi) - (y - matVec X b)) := by rw [hresdiff]
      _ = res_i - res_b := by
          dsimp [res_i, res_b]
          exact matVec_sub X.transpose (y - matVec X bi) (y - matVec X b)
  have hsupport_iff : ∀ (v : Vec p) (j : Fin p), j ∈ support v ↔ v j ≠ 0 := by
    intro v j
    simp [support]
  have hlower_of_low : ∀ j ∈ Low, a * lam_i ≤ |(matVec X.transpose z) j| := by
    intro j hj
    have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
    have hgi_lt : |gi j| < 1 - a := (Finset.mem_filter.mp hj).2
    have hbj : b j ≠ 0 := (hsupport_iff b j).mp (Finset.mem_sdiff.mp hjS).1
    have hbi0 : bi j = 0 := by
      by_contra hne
      exact (Finset.mem_sdiff.mp hjS).2 ((hsupport_iff bi j).mpr hne)
    have hgj : g j = if 0 < b j then (1 : ℝ) else -1 := hgsign j hbj
    have hg_abs : |g j| = 1 := by
      rw [hgj]
      split_ifs <;> norm_num
    have hres_i_coord : res_i j = lam_i * gi j := by
      rw [hres_i_eq]
      simp [PiLp.smul_apply, smul_eq_mul]
    have hstrict_j := hstrict j hbi0
    have hgi_lt_one : |gi j| < 1 := by
      have hlin : lam_i * |gi j| < lam_i := by
        have habs : |res_i j| = lam_i * |gi j| := by
          rw [hres_i_coord, abs_mul, abs_of_pos hlam_i]
        linarith
      nlinarith [hlam_i, hlin]
    have hcoord : (matVec X.transpose z) j = lam_i * gi j - lam * g j := by
      have := congrArg (fun v : Vec p => v j) hz_eq
      rw [hres_i_eq, hres_b_eq] at this
      simpa [PiLp.smul_apply, smul_eq_mul] using this
    have htri : |lam * g j| ≤
        |lam_i * gi j - lam * g j| + |lam_i * gi j| := by
      have h := abs_add_le (-(lam_i * gi j)) (lam_i * gi j - lam * g j)
      have hsum : -(lam_i * gi j) + (lam_i * gi j - lam * g j) = -(lam * g j) := by ring
      have h' : |lam * g j| ≤ |-(lam_i * gi j)| + |lam_i * gi j - lam * g j| := by
        simpa [hsum] using h
      rw [abs_neg, add_comm] at h'
      exact h'
    have hlam_g_abs : |lam * g j| = lam := by
      rw [abs_mul, abs_of_pos hlam, hg_abs, mul_one]
    have hlami_gi_abs : |lam_i * gi j| = lam_i * |gi j| := by
      rw [abs_mul, abs_of_pos hlam_i]
    have hge_raw : lam - lam_i * |gi j| ≤ |(matVec X.transpose z) j| := by
      rw [hcoord]
      linarith [htri, hlam_g_abs, hlami_gi_abs]
    have hle_one : a ≤ 1 - |gi j| := by linarith [hgi_lt]
    have hprod : a * lam_i ≤ lam_i * (1 - |gi j|) := by
      have := mul_le_mul_of_nonneg_left hle_one hlam_i.le
      simpa [mul_comm] using this
    have hprod' : lam_i * (1 - |gi j|) = lam_i - lam_i * |gi j| := by ring
    have hge_lam : lam_i - lam_i * |gi j| ≤ lam - lam_i * |gi j| := by linarith
    linarith
  have hS_sub : S ⊆ Near ∪ Low := by
    intro j hj
    have hbj : b j ≠ 0 := (hsupport_iff b j).mp (Finset.mem_sdiff.mp hj).1
    have hbi0 : bi j = 0 := by
      by_contra hne
      exact (Finset.mem_sdiff.mp hj).2 ((hsupport_iff bi j).mpr hne)
    have hres_i_coord : res_i j = lam_i * gi j := by
      rw [hres_i_eq]
      simp [PiLp.smul_apply, smul_eq_mul]
    have hres_abs : |res_i j| = lam_i * |gi j| := by
      rw [hres_i_coord, abs_mul, abs_of_pos hlam_i]
    have hstrict_j := hstrict j hbi0
    by_cases hge : 1 - a ≤ |gi j|
    · have hNear : j ∈ Near := by
        simp only [Near, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rw [hres_abs]
          nlinarith [hlam_i, hge]
        · exact hstrict_j
      rw [Finset.mem_union]
      exact Or.inl hNear
    · have hlt : |gi j| < 1 - a := lt_of_not_ge hge
      have hLow : j ∈ Low := by
        simp only [Low, Finset.mem_filter]
        exact ⟨hj, hlt⟩
      rw [Finset.mem_union]
      exact Or.inr hLow
  have hS_card : (S.card : ℝ) ≤ (Near.card : ℝ) + (Low.card : ℝ) := by
    have hnat := card_le_card_union_of_subset S Near Low hS_sub
    exact_mod_cast hnat
  have hNear_le : (Near.card : ℝ) ≤ omega * (p : ℝ) / 4 := by
    simpa [Near, res_i] using hnear
  have hznorm_le : ‖z‖ ≤ D * cB2 * Real.sqrt (Δ * (p : ℝ)) := by
    have h1 : ‖z‖ ≤ opNorm2 X * ‖b - bi‖ := norm_matVec_le_opNorm2_mul X (b - bi)
    have h2 : opNorm2 X * ‖b - bi‖ ≤ D * (cB2 * Real.sqrt (Δ * (p : ℝ))) := by
      exact mul_le_mul hop hB2 (norm_nonneg _) hD.le
    calc
      ‖z‖ ≤ opNorm2 X * ‖b - bi‖ := h1
      _ ≤ D * (cB2 * Real.sqrt (Δ * (p : ℝ))) := h2
      _ = D * cB2 * Real.sqrt (Δ * (p : ℝ)) := by ring
  have hLow_le : (Low.card : ℝ) ≤ omega * (p : ℝ) / 4 := by
    by_cases hz0 : z = 0
    · have hLow_empty : Low = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hge := hlower_of_low j hj
        have hzero : |(matVec X.transpose z) j| = 0 := by
          rw [hz0]
          simp [matVec_zero]
        have hpos : 0 < a * lam_i := mul_pos ha hlam_i
        linarith
      simp [hLow_empty]
      positivity
    · let u : Vec n := (‖z‖)⁻¹ • z
      have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hznorm_pos)]
        exact inv_mul_cancel₀ hznorm_pos.ne'
      have hLow_sub : Low ⊆ Finset.univ.filter (fun j : Fin p =>
          r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|) := by
        intro j hj
        have hge := hlower_of_low j hj
        have hcoord_u : (matVec X.transpose u) j =
            (‖z‖)⁻¹ * (matVec X.transpose z) j := by
          dsimp [u]
          rw [matVec_smul]
          simp [PiLp.smul_apply, smul_eq_mul]
        have habs_u : |(matVec X.transpose u) j| =
            |(matVec X.transpose z) j| / ‖z‖ := by
          rw [hcoord_u, abs_mul, abs_of_pos (inv_pos.mpr hznorm_pos)]
          field_simp [hznorm_pos.ne']
        have hnum_nonneg : 0 ≤ a * lamMin := mul_nonneg ha.le hlamMin.le
        have hdenpos : 0 < D * cB2 * Real.sqrt (Δ * (p : ℝ)) := by positivity
        have h1 : a * lamMin / (D * cB2 * Real.sqrt (Δ * (p : ℝ))) ≤
            a * lamMin / ‖z‖ :=
          div_le_div_of_nonneg_left hnum_nonneg hznorm_pos hznorm_le
        have h2 : a * lamMin / ‖z‖ ≤ a * lam_i / ‖z‖ := by
          apply div_le_div_of_nonneg_right
          exact mul_le_mul_of_nonneg_left hlamMin_le ha.le
          exact hznorm_pos.le
        have h3 : a * lam_i / ‖z‖ ≤ |(matVec X.transpose z) j| / ‖z‖ :=
          div_le_div_of_nonneg_right hge hznorm_pos.le
        have hlowbound : a * lamMin / (D * cB2 * Real.sqrt (Δ * (p : ℝ))) ≤
            |(matVec X.transpose u) j| := by
          rw [habs_u]
          linarith
        have hratio := r_div_sqrt_n_lt_lower hδ ha hlamMin hD hcB2 hΔ hp hn hsqrtn hr
        have hgt : r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j| :=
          lt_of_lt_of_le hratio hlowbound
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgt
      have hLow_card_big : (Low.card : ℝ) ≤
          ((Finset.univ.filter (fun j : Fin p =>
            r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hLow_sub)
      exact hLow_card_big.trans (hInner u hu_norm)
  have hsum : omega * (p : ℝ) / 4 + omega * (p : ℝ) / 4 =
      omega * (p : ℝ) / 2 := by ring
  have hS_goal : (S.card : ℝ) ≤ omega * (p : ℝ) / 2 := by linarith
  simpa [S] using hS_goal

/-! ### Fixed-knot events used in the grid argument -/

def VTEvent {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    (fam : LassoFamily n p σ ν) (F : ℝ → ℝ → ℝ × ℝ) (ε : ℝ)
    (li tol : ℝ) (k : ℕ) : Set (Sample (n k) (p k)) :=
  {ω | |(Vof (fam.betaHat k) ω li : ℝ) / (p k : ℝ) -
        fdInf ν ε (F σ li).1| < tol ∧
      |(Tof (fam.betaHat k) ω li : ℝ) / (p k : ℝ) -
        tdInf ν ε (F σ li).1 (F σ li).2| < tol}

def KKTEvent {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    (fam : LassoFamily n p σ ν) (li : ℝ) (k : ℕ) :
    Set (Sample (n k) (p k)) :=
  {ω | ∀ j : Fin (p k), fam.betaHat k ω li j = 0 →
    |(matVec (Xof ω).transpose
      (yOf ω - matVec (Xof ω) (fam.betaHat k ω li))) j| < li}

def NearEvent {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    (fam : LassoFamily n p σ ν) (li a omegaVar : ℝ) (k : ℕ) :
    Set (Sample (n k) (p k)) :=
  {ω | ((Finset.univ.filter (fun j : Fin (p k) =>
      (1 - a) * li ≤ |(matVec (Xof ω).transpose
          (yOf ω - matVec (Xof ω) (fam.betaHat k ω li))) j| ∧
      |(matVec (Xof ω).transpose
          (yOf ω - matVec (Xof ω) (fam.betaHat k ω li))) j| < li)).card : ℝ) ≤
        omegaVar * (p k : ℝ) / 4}

def SmallEvent {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    (fam : LassoFamily n p σ ν) (li nu0 omegaVar : ℝ) (k : ℕ) :
    Set (Sample (n k) (p k)) :=
  {ω | ((Finset.univ.filter (fun j : Fin (p k) =>
      0 < |fam.betaHat k ω li j| ∧
        |fam.betaHat k ω li j| < nu0)).card : ℝ) ≤ omegaVar * (p k : ℝ) / 4}

def KnotEvent {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    (fam : LassoFamily n p σ ν) (F : ℝ → ℝ → ℝ × ℝ) (ε : ℝ)
    (lamMin lamMax : ℝ) (m : ℕ) (a nu0 omegaVar tol : ℝ) (i k : ℕ) :
    Set (Sample (n k) (p k)) :=
  let li := gridLam lamMin lamMax m i
  VTEvent fam F ε li tol k ∩
    ((KKTEvent fam li k ∩ NearEvent fam li a omegaVar k) ∩
      SmallEvent fam li nu0 omegaVar k)

lemma measurableSet_knotEvent {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    (fam : LassoFamily n p σ ν) (F : ℝ → ℝ → ℝ × ℝ) (ε : ℝ)
    (lamMin lamMax : ℝ) (m : ℕ) (a nu0 omegaVar tol : ℝ) (i k : ℕ) :
    MeasurableSet (KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m
      a nu0 omegaVar tol i k) := by
  classical
  unfold KnotEvent VTEvent KKTEvent NearEvent SmallEvent
  set li := gridLam lamMin lamMax m i
  have hβ := fam.measurable_betaHat k li
  have hVT : MeasurableSet {ω : Sample (n k) (p k) |
      |(Vof (fam.betaHat k) ω li : ℝ) / (p k : ℝ) -
          fdInf ν ε (F σ li).1| < tol ∧
        |(Tof (fam.betaHat k) ω li : ℝ) / (p k : ℝ) -
          tdInf ν ε (F σ li).1 (F σ li).2| < tol} :=
    measurableSet_VT_tol_fixed (fam.betaHat k) li tol
      (fdInf ν ε (F σ li).1)
      (tdInf ν ε (F σ li).1 (F σ li).2) hβ
  have hKKT := measurableSet_strict_kkt_fixed (fam.betaHat k) li hβ
  have hNear := measurableSet_nearSat_fixed (fam.betaHat k) a li omegaVar hβ
  have hSmall := measurableSet_smallCoeff_fixed (fam.betaHat k) li nu0 omegaVar hβ
  exact hVT.inter ((hKKT.inter hNear).inter hSmall)

lemma tendstoProbOne_knotEvent
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε) (fam : LassoFamily n p σ ν)
    (F : ℝ → ℝ → ℝ × ℝ)
    (hstate : ∀ lam, 0 < lam → IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax)
    {m : ℕ} (hm : 0 < m) {a nu0 omegaVar tol : ℝ}
    (homega : 0 < omegaVar) (htol : 0 < tol)
    (hNearU : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ∀ lam ∈ Set.Icc lamMin lamMax,
        ((Finset.univ.filter (fun j : Fin (p k) =>
          (1 - a) * lam ≤ |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (fam.betaHat k ω lam))) j| ∧
          |(matVec (Xof ω).transpose
            (yOf ω - matVec (Xof ω) (fam.betaHat k ω lam))) j| < lam)).card : ℝ) ≤
              omegaVar * (p k : ℝ) / 4))
    (hSmallU : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ∀ lam ∈ Set.Icc lamMin lamMax,
        ((Finset.univ.filter (fun j : Fin (p k) =>
          0 < |fam.betaHat k ω lam j| ∧
            |fam.betaHat k ω lam j| < nu0)).card : ℝ) ≤
              omegaVar * (p k : ℝ) / 4))
    {i : ℕ} (hi : i ≤ m) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (KnotEvent (n := n) (p := p) fam F ε lamMin lamMax m a nu0 omegaVar tol i) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  set li := gridLam lamMin lamMax m i
  have hli_mem : li ∈ Set.Icc lamMin lamMax :=
    gridLam_mem_interval lamMin lamMax hm hlamLt.le hi
  have hli_pos : 0 < li := lt_of_lt_of_le hlamMin hli_mem.1
  have hstate_i := hstate li hli_pos
  have hVT := tendstoProbOne_VT_tol_fixed hδ hε0 hε1 hσ hli_pos hnp hν fam hstate_i htol
  have hKKT := lasso_generic_strict_kkt hδ hε0 hε1 hσ.le hli_pos hnp hν fam
  have hNear : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (NearEvent fam li a omegaVar) := by
    refine TendstoProbOne.mono (fun k ω hω => ?_) hNearU
    exact hω li hli_mem
  have hSmall : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (SmallEvent fam li nu0 omegaVar) := by
    refine TendstoProbOne.mono (fun k ω hω => ?_) hSmallU
    exact hω li hli_mem
  have hVT' : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (VTEvent fam F ε li tol) := by
    simpa [VTEvent] using hVT
  have hKKT' : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (KKTEvent fam li) := by
    simpa [KKTEvent] using hKKT
  have hNear' : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (NearEvent fam li a omegaVar) := hNear
  have hSmall' : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (SmallEvent fam li nu0 omegaVar) := hSmall
  have hVT_m : ∀ k, MeasurableSet (VTEvent (n := n) (p := p) fam F ε li tol k) :=
    fun k => measurableSet_VT_tol_fixed (fam.betaHat k) li tol
      (fdInf ν ε (F σ li).1)
      (tdInf ν ε (F σ li).1 (F σ li).2)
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
  have hVT'_m : ∀ k, MeasurableSet (VTEvent (n := n) (p := p) fam F ε li tol k) := hVT_m
  have hKKT_Near := TendstoProbOne.inter hKKT_m hNear_m hKKT' hNear'
  have hKKT_Near_m : ∀ k, MeasurableSet
      (KKTEvent (n := n) (p := p) fam li k ∩ NearEvent (n := n) (p := p) fam li a omegaVar k) :=
    fun k => (hKKT_m k).inter (hNear_m k)
  have hInner := TendstoProbOne.inter hKKT_Near_m hSmall_m hKKT_Near hSmall'
  have hInner_m : ∀ k, MeasurableSet
      ((KKTEvent (n := n) (p := p) fam li k ∩
        NearEvent (n := n) (p := p) fam li a omegaVar k) ∩
        SmallEvent (n := n) (p := p) fam li nu0 omegaVar k) :=
    fun k => ((hKKT_m k).inter (hNear_m k)).inter (hSmall_m k)
  have hAll := TendstoProbOne.inter hVT'_m hInner_m hVT' hInner
  simpa [KnotEvent] using hAll

end
end LassoFDR
