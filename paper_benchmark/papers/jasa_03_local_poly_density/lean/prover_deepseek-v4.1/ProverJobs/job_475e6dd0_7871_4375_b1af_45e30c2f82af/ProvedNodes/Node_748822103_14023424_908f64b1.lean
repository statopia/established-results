import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2939413491_7152d3d2_64d6bfea
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3924597607_d30cdd8c_37121c3d

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem support_gap_volume_ratio_zero_from_peano_and_14023424 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) (hxS : x ∈ MeasureTheory.Measure.support ν)
    (f : ℝ) (hf : 0 < f)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hleft : ∀ ε : ℝ, 0 < ε →
      ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x)
    (hpeano : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℝ, y ∈ MeasureTheory.Measure.support ν → |y - x| < δ →
          |Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν x -
              f * (y - x)| ≤ ε * |y - x|)
    (hupper : ∀ η : ℝ, 0 < η →
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ u v : ℝ,
          u ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ) →
          v ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ) →
          u < v →
            Statlib.StatFoundation.Convergence.populationCDF ν v -
                Statlib.StatFoundation.Convergence.populationCDF ν u ≤
              (f + η) * (v - u)),
    Filter.Tendsto
      (fun r : ℝ =>
        (volume (Set.Icc (x - r) x \ MeasureTheory.Measure.support ν)).toReal / r)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (0 : ℝ)) := by
  /- @proof-region region.target-node.session.5da34d7a6bf285c5 begin -/
  intro ν instν x hxS f hf hF_cont hleft hpeano hupper
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro κ hκ
  let q : ℝ := f * κ / (64 * (f + κ + 1))
  have hfκ1 : 0 < f + κ + 1 := by linarith
  have hden : 0 < 64 * (f + κ + 1) := by positivity
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos (mul_pos hf hκ) hden
  have hq_lt_f : q < f := by
    dsimp [q]
    rw [div_lt_iff₀ hden]
    have hκ_lt : κ < 64 * (f + κ + 1) := by linarith
    exact mul_lt_mul_of_pos_left hκ_lt hf
  have h4q_lt : 4 * q < κ * (f + q) := by
    have hfκ : 0 < f * κ := mul_pos hf hκ
    have h4q_lt_kf : 4 * q < κ * f := by
      have h4q_eq : 4 * q = (f * κ) / (16 * (f + κ + 1)) := by
        dsimp [q]
        field_simp
        ring
      rw [h4q_eq]
      rw [div_lt_iff₀ (by positivity : 0 < 16 * (f + κ + 1))]
      have hbig : 1 < 16 * (f + κ + 1) := by linarith
      have hbig_mul := mul_lt_mul_of_pos_left hbig hfκ
      simpa [mul_comm, mul_left_comm, mul_assoc] using hbig_mul
    have hkf_lt : κ * f < κ * (f + q) :=
      mul_lt_mul_of_pos_left (by linarith) hκ
    exact lt_trans h4q_lt_kf hkf_lt
  rcases hpeano q hq with ⟨δ, hδpos, hpeanoδ⟩
  rcases hupper q hq with ⟨ρ, hρpos, hupperρ⟩
  rcases exists_support_point_near_window_left_7152d3d2 ν x f hxS hf hF_cont hleft hpeano (1 : ℝ) zero_lt_one with
    ⟨R₁, hR₁pos, hR₁⟩
  let R : ℝ := min R₁ (min (δ / 2) (ρ / 2))
  have hRpos : 0 < R := by
    dsimp [R]
    exact lt_min hR₁pos (lt_min (by linarith) (by linarith))
  refine ⟨R, hRpos, ?_⟩
  intro r hr hrRdist
  have hrpos : 0 < r := hr
  have hrR : r < R := by
    have h := hrRdist
    rw [Real.dist_eq, sub_zero, abs_of_pos hrpos] at h
    exact h
  have hrR₁ : r < R₁ := by
    have hle : R ≤ R₁ := min_le_left _ _
    linarith
  have hrδ₂ : r < δ / 2 := by
    have h1 : R ≤ min (δ / 2) (ρ / 2) := min_le_right _ _
    have h2 : min (δ / 2) (ρ / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hrρ₂ : r < ρ / 2 := by
    have h1 : R ≤ min (δ / 2) (ρ / 2) := min_le_right _ _
    have h2 : min (δ / 2) (ρ / 2) ≤ ρ / 2 := min_le_right _ _
    linarith
  rcases hR₁ r hrpos hrR₁ with ⟨z, hzS, hzx, hnonneg, hle1⟩
  have hle1' : x - r - z ≤ r := by simpa using hle1
  let L : ℝ := x - z
  have hL_lower : r ≤ L := by dsimp [L]; linarith
  have hL_upper : L ≤ 2 * r := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  have hL_ltδ : L < δ := by linarith
  have hL_ltρ : L < ρ := by linarith
  have hzx_abs : |z - x| = L := by
    have hneg : z - x < 0 := by linarith
    rw [abs_of_neg hneg]
    dsimp [L]
    ring
  have hL_δabs : |z - x| < δ := by simpa [hzx_abs] using hL_ltδ
  have hz_gt : x - ρ < z := by
    dsimp [L] at hL_ltρ
    linarith
  have hz_lt_plus : z < x + ρ := by linarith
  have hpz := hpeanoδ z hzS hL_δabs
  have hpz_upper := (abs_le.mp hpz).2
  have hzmx : z - x = -L := by dsimp [L]; ring
  have hpz_upper' :
      Statlib.StatFoundation.Convergence.populationCDF ν z -
          Statlib.StatFoundation.Convergence.populationCDF ν x + f * L ≤ q * L := by
    have h := hpz_upper
    rw [hzx_abs] at h
    rw [hzmx] at h
    simpa using h
  have hlower :
      (f - q) * L ≤
        Statlib.StatFoundation.Convergence.populationCDF ν x -
          Statlib.StatFoundation.Convergence.populationCDF ν z := by
    nlinarith [hpz_upper']
  have h_inc : ∀ u v : ℝ,
      u ∈ MeasureTheory.Measure.support ν →
      v ∈ MeasureTheory.Measure.support ν →
      z ≤ u → u < v → v ≤ x →
      Statlib.StatFoundation.Convergence.populationCDF ν v -
          Statlib.StatFoundation.Convergence.populationCDF ν u ≤
        (f + q) * (v - u) := by
    intro u v huS hvS hzu huv hvx
    have huI : u ∈ Set.Ioo (x - ρ) (x + ρ) := by
      constructor
      · linarith
      · linarith
    have hvI : v ∈ Set.Ioo (x - ρ) (x + ρ) := by
      constructor
      · linarith
      · linarith
    exact hupperρ u v ⟨huS, huI⟩ ⟨hvS, hvI⟩ huv
  have hupper_le :=
    cdf_increment_le_mul_volume_support_d30cdd8c ν z x (f + q) hzx hzS hxS
      (by linarith) hF_cont h_inc
  let V : ℝ := (volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν)).toReal
  let G : ℝ := (volume (Set.Icc z x \ MeasureTheory.Measure.support ν)).toReal
  have hupper_le' :
      Statlib.StatFoundation.Convergence.populationCDF ν x -
          Statlib.StatFoundation.Convergence.populationCDF ν z ≤ (f + q) * V := by
    simpa [V] using hupper_le
  have hFG : (f - q) * L ≤ (f + q) * V := le_trans hlower hupper_le'
  have hSmeas : MeasurableSet (MeasureTheory.Measure.support ν) :=
    (MeasureTheory.Measure.isClosed_support (μ := ν)).measurableSet
  have hIccMeas : MeasurableSet (Set.Icc z x) := measurableSet_Icc
  have hdiffMeas : MeasurableSet (Set.Icc z x \ MeasureTheory.Measure.support ν) :=
    hIccMeas.diff hSmeas
  have hdisj : Disjoint (Set.Icc z x ∩ MeasureTheory.Measure.support ν)
      (Set.Icc z x \ MeasureTheory.Measure.support ν) := by
    rw [Set.disjoint_left]
    intro a ha hb
    exact hb.2 ha.2
  have hunion : (Set.Icc z x ∩ MeasureTheory.Measure.support ν) ∪
      (Set.Icc z x \ MeasureTheory.Measure.support ν) = Set.Icc z x := by
    ext a
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      by_cases haS : a ∈ MeasureTheory.Measure.support ν
      · exact Or.inl ⟨ha, haS⟩
      · exact Or.inr ⟨ha, haS⟩
  have hvol_split_enn : volume (Set.Icc z x) =
      volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν) +
      volume (Set.Icc z x \ MeasureTheory.Measure.support ν) := by
    calc
      volume (Set.Icc z x) =
          volume ((Set.Icc z x ∩ MeasureTheory.Measure.support ν) ∪
            (Set.Icc z x \ MeasureTheory.Measure.support ν)) := by rw [hunion]
      _ = volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν) +
          volume (Set.Icc z x \ MeasureTheory.Measure.support ν) := by
        exact measure_union hdisj hdiffMeas
  have hIcc_ne_top : volume (Set.Icc z x) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hVne : volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν) ≠ ⊤ :=
    ne_top_of_le_ne_top hIcc_ne_top (measure_mono Set.inter_subset_left)
  have hGne : volume (Set.Icc z x \ MeasureTheory.Measure.support ν) ≠ ⊤ :=
    ne_top_of_le_ne_top hIcc_ne_top (measure_mono Set.diff_subset)
  have hsplit_real : V + G = L := by
    have hto := congrArg ENNReal.toReal hvol_split_enn
    rw [ENNReal.toReal_add hVne hGne] at hto
    have hIccReal : (volume (Set.Icc z x)).toReal = L := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (show 0 ≤ x - z by linarith)]
    rw [hIccReal] at hto
    dsimp [V, G]
    exact hto.symm
  have hV_eq : V = L - G := by linarith
  have hFG' : (f - q) * L ≤ (f + q) * (L - G) := by
    simpa [hV_eq] using hFG
  have hGG : (f + q) * G ≤ (2 * q) * L := by
    nlinarith [hFG']
  have hG_mul : (f + q) * G ≤ 4 * q * r := by
    have h2q_nonneg : 0 ≤ 2 * q := by linarith
    have hstep : (2 * q) * L ≤ (2 * q) * (2 * r) :=
      mul_le_mul_of_nonneg_left hL_upper h2q_nonneg
    calc
      (f + q) * G ≤ (2 * q) * L := hGG
      _ ≤ (2 * q) * (2 * r) := hstep
      _ = 4 * q * r := by ring
  have h4qr : 4 * q * r < κ * (f + q) * r :=
    mul_lt_mul_of_pos_right h4q_lt hrpos
  have hfq_pos : 0 < f + q := by linarith
  have hGκ : G < κ * r := by
    have hlt : (f + q) * G < (f + q) * (κ * r) := by
      calc
        (f + q) * G ≤ 4 * q * r := hG_mul
        _ < κ * (f + q) * r := h4qr
        _ = (f + q) * (κ * r) := by ring
    by_contra hnot
    have hle_not : κ * r ≤ G := by linarith
    have hmul : (f + q) * (κ * r) ≤ (f + q) * G :=
      mul_le_mul_of_nonneg_left hle_not (le_of_lt hfq_pos)
    linarith
  have hz_le_xr : z ≤ x - r := by linarith
  have hsub : Set.Icc (x - r) x \ MeasureTheory.Measure.support ν ⊆
      Set.Icc z x \ MeasureTheory.Measure.support ν := by
    intro t ht
    rcases ht with ⟨htI, htS⟩
    refine ⟨⟨?_, htI.2⟩, htS⟩
    linarith [htI.1, hz_le_xr]
  have hGtot_le :
      (volume (Set.Icc (x - r) x \ MeasureTheory.Measure.support ν)).toReal ≤ G := by
    dsimp [G]
    exact ENNReal.toReal_mono hGne (measure_mono hsub)
  have hGtotκ :
      (volume (Set.Icc (x - r) x \ MeasureTheory.Measure.support ν)).toReal < κ * r :=
    lt_of_le_of_lt hGtot_le hGκ
  have hgoal_div :
      (volume (Set.Icc (x - r) x \ MeasureTheory.Measure.support ν)).toReal / r < κ :=
    (div_lt_iff₀ hrpos).mpr hGtotκ
  have hnonneg :
      0 ≤ (volume (Set.Icc (x - r) x \ MeasureTheory.Measure.support ν)).toReal / r :=
    div_nonneg ENNReal.toReal_nonneg (le_of_lt hrpos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hgoal_div
  /- @proof-region region.target-node.session.5da34d7a6bf285c5 end -/

end Statlib.Imported

