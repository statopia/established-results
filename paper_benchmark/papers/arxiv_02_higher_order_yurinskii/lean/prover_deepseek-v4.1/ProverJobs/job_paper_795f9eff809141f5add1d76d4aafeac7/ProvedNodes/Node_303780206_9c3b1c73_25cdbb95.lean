import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_617258109_304c0eba_6f1a75e4

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem smooth_g_support_bounds_9c3b1c73 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (A : Set (Fin d → ℝ))
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (η : ℝ) (hη : 0 < η),
    IsOpen (strictEnlarge A p η) ∧
    MeasurableSet (strictEnlarge A p η) ∧
    Measurable (smoothG A p η) ∧
    (∀ y : Fin d → ℝ, 0 ≤ smoothG A p η y ∧ smoothG A p η y ≤ 1) ∧
    (∀ y : Fin d → ℝ, (∃ a ∈ A, lpNorm p (y - a) ≤ η) → smoothG A p η y = 1) ∧
    (∀ y : Fin d → ℝ,
      indicatorOne (strictEnlarge A p η) y ≤ smoothG A p η y ∧
      smoothG A p η y ≤ indicatorOne (strictEnlarge A p (2 * η)) y) := by
  /- @proof-region region.target-node.session.99a11ed6581023aa begin -/
  intro d hd A p hp η hη
  rcases lp_norm_properties_304c0eba d hd p hp with
    ⟨hpos, hhom, hneg, htri, hcont, hmeasp⟩
  have hOpen : IsOpen (strictEnlarge A p η) := by
    have hEq : strictEnlarge A p η =
        ⋃ a : A, {x : Fin d → ℝ | lpNorm p (x - a.1) < η} := by
      ext x
      simp [strictEnlarge]
    rw [hEq]
    exact isOpen_iUnion fun a =>
      isOpen_lt (hcont.comp (continuous_id.sub continuous_const)) continuous_const
  refine ⟨hOpen, hOpen.measurableSet, ?_, ?_, ?_, ?_⟩
  · let B : Set (Fin d → ℝ) := strictEnlarge A p η
    have hpreopen : ∀ t : ℝ≥0∞,
        IsOpen {x : Fin d → ℝ | setLpDist p B x < t} := by
      intro t
      have hEq : {x : Fin d → ℝ | setLpDist p B x < t} =
          ⋃ b : B, {x : Fin d → ℝ |
            ENNReal.ofReal (lpNorm p (x - b.1)) < t} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, setLpDist]
        exact iInf_lt_iff
      rw [hEq]
      exact isOpen_iUnion fun b =>
        isOpen_Iio.preimage
          (ENNReal.continuous_ofReal.comp
            (hcont.comp (continuous_id.sub continuous_const)))
    have hBmeas : Measurable (fun x => setLpDist p B x) := by
      rw [measurable_iff_comap_le,
        BorelSpace.measurable_eq (α := ℝ≥0∞),
        borel_eq_generateFrom_Iio (ℝ≥0∞),
        MeasurableSpace.comap_generateFrom]
      apply MeasurableSpace.generateFrom_le
      rintro u ⟨v, ⟨t, rfl⟩, rfl⟩
      exact (hpreopen t).measurableSet
    have hRealmeas : Measurable (fun x => (setLpDist p B x).toReal) :=
      hBmeas.ennreal_toReal
    have hsubmeas : Measurable (fun x : Fin d → ℝ =>
        1 - (setLpDist p B x).toReal / η) :=
      measurable_const.sub (hRealmeas.div_const η)
    have hmaxmeas : Measurable (fun x : Fin d → ℝ =>
        max (1 - (setLpDist p B x).toReal / η) 0) :=
      hsubmeas.max measurable_const
    have hsetmeas : MeasurableSet {x : Fin d → ℝ | setLpDist p B x = ⊤} :=
      hBmeas (measurableSet_singleton ⊤)
    change Measurable (fun x : Fin d → ℝ =>
      if setLpDist p B x = ⊤ then (0 : ℝ)
      else max (1 - (setLpDist p B x).toReal / η) 0)
    exact Measurable.ite hsetmeas measurable_const hmaxmeas
  · intro y
    unfold smoothG
    split_ifs with htop
    · constructor <;> norm_num
    · constructor
      · exact le_max_right _ _
      · apply max_le
        · have hdiv : 0 ≤ (setLpDist p (strictEnlarge A p η) y).toReal / η :=
              div_nonneg ENNReal.toReal_nonneg hη.le
          linarith
        · norm_num
  · intro y ⟨a, ha, hle⟩
    let B : Set (Fin d → ℝ) := strictEnlarge A p η
    let v : Fin d → ℝ := y - a
    let L : ℝ := lpNorm p v
    have hL0 : 0 ≤ L := (hpos v).1
    have hL1 : 0 < L + 1 := by linarith
    have hdist_le : setLpDist p B y ≤ 0 := by
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      let δ : ℝ := min (1 / 2 : ℝ) ((ε : ℝ) / (2 * (L + 1)))
      have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
      have hδpos : 0 < δ := by
        apply lt_min
        · norm_num
        · exact div_pos hεr (mul_pos (by norm_num) hL1)
      have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
      have hδε : δ ≤ (ε : ℝ) / (2 * (L + 1)) := min_le_right _ _
      let b : Fin d → ℝ := a + (1 - δ) • v
      have hba : b - a = (1 - δ) • v := by
        ext j
        simp [b]
      have hyb : y - b = δ • v := by
        ext j
        simp [b, v]
        ring
      have ht0 : 0 ≤ 1 - δ := by linarith
      have hbmem : b ∈ B := by
        refine ⟨a, ha, ?_⟩
        change lpNorm p (b - a) < η
        rw [hba, hhom (1 - δ) v ht0]
        have h1 : (1 - δ) * L ≤ (1 - δ) * η :=
          mul_le_mul_of_nonneg_left hle ht0
        have h2 : (1 - δ) * η < 1 * η :=
          mul_lt_mul_of_pos_right (by linarith) hη
        simpa using lt_of_le_of_lt h1 h2
      have hdist_lt : lpNorm p (y - b) < (ε : ℝ) := by
        have hybnorm : lpNorm p (y - b) = δ * L := by
          rw [hyb, hhom δ v hδpos.le]
        rw [hybnorm]
        have h1 : δ * L ≤ δ * (L + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hδpos.le
        have h2 : δ * (L + 1) ≤ ((ε : ℝ) / (2 * (L + 1))) * (L + 1) :=
          mul_le_mul_of_nonneg_right hδε hL1.le
        have h3 : ((ε : ℝ) / (2 * (L + 1))) * (L + 1) = (ε : ℝ) / 2 := by
          field_simp [ne_of_gt hL1]
        nlinarith
      have hleε : setLpDist p B y ≤ (ε : ℝ≥0∞) := by
        calc
          setLpDist p B y ≤ ENNReal.ofReal (lpNorm p (y - b)) := by
            exact iInf_le (f := fun c : B => ENNReal.ofReal (lpNorm p (y - c.1)))
              ⟨b, hbmem⟩
          _ ≤ (ε : ℝ≥0∞) := ENNReal.ofReal_le_coe.mpr hdist_lt.le
      simpa using hleε
    have hdist0 : setLpDist p B y = 0 := le_antisymm hdist_le (zero_le _)
    have hg1 : smoothG A p η y = 1 := by
      unfold smoothG
      rw [show setLpDist p (strictEnlarge A p η) y = 0 from hdist0]
      norm_num
    exact hg1
  · intro y
    have hg0 : 0 ≤ smoothG A p η y := by
      unfold smoothG
      split_ifs with htop
      · norm_num
      · exact le_max_right _ _
    have hg1le : smoothG A p η y ≤ 1 := by
      unfold smoothG
      split_ifs with htop
      · norm_num
      · apply max_le
        · have hdiv : 0 ≤ (setLpDist p (strictEnlarge A p η) y).toReal / η :=
              div_nonneg ENNReal.toReal_nonneg hη.le
          linarith
        · norm_num
    constructor
    · by_cases hy : y ∈ strictEnlarge A p η
      · have hd0 : setLpDist p (strictEnlarge A p η) y = 0 := by
          have hdist_le0 : setLpDist p (strictEnlarge A p η) y ≤ 0 := by
            have hterm : setLpDist p (strictEnlarge A p η) y ≤
                ENNReal.ofReal (lpNorm p (y - y)) := by
              exact iInf_le
                (f := fun c : strictEnlarge A p η =>
                  ENNReal.ofReal (lpNorm p (y - c.1))) ⟨y, hy⟩
            have hz : lpNorm p (y - y) = 0 := (hpos (y - y)).2.mpr (sub_self y)
            calc
              setLpDist p (strictEnlarge A p η) y
                  ≤ ENNReal.ofReal (lpNorm p (y - y)) := hterm
              _ = (0 : ℝ≥0∞) := by rw [hz]; simp
          exact le_antisymm hdist_le0 (zero_le _)
        have hdg : smoothG A p η y = 1 := by
          unfold smoothG
          rw [hd0]
          norm_num
        simpa [indicatorOne, hy, hdg]
      · simpa [indicatorOne, hy] using hg0
    · by_cases hgpos : 0 < smoothG A p η y
      · have hdist_ne_top :
            setLpDist p (strictEnlarge A p η) y ≠ ⊤ := by
          intro htop
          have hzeroG : smoothG A p η y = 0 := by
            unfold smoothG
            rw [if_pos htop]
          linarith
        have hsmooth_eq : smoothG A p η y =
            max (1 - (setLpDist p (strictEnlarge A p η) y).toReal / η) 0 := by
          unfold smoothG
          rw [if_neg hdist_ne_top]
        have hposbase :
            0 < 1 - (setLpDist p (strictEnlarge A p η) y).toReal / η := by
          by_contra hle
          push_neg at hle
          have hmaxle :
              max (1 - (setLpDist p (strictEnlarge A p η) y).toReal / η) 0 ≤ 0 :=
            max_le hle le_rfl
          rw [← hsmooth_eq] at hmaxle
          linarith
        have hq_lt :
            (setLpDist p (strictEnlarge A p η) y).toReal / η < 1 := by
          linarith
        have htoReal_lt :
            (setLpDist p (strictEnlarge A p η) y).toReal < η := by
          have hmul := mul_lt_mul_of_pos_right hq_lt hη
          have hqη :
              ((setLpDist p (strictEnlarge A p η) y).toReal / η) * η =
              (setLpDist p (strictEnlarge A p η) y).toReal := by
            field_simp [ne_of_gt hη]
          simpa [hqη] using hmul
        have hdist_lt :
            setLpDist p (strictEnlarge A p η) y < ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_toReal hdist_ne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr htoReal_lt
        obtain ⟨b, hb_lt⟩ :=
          (iInf_lt_iff
            (f := fun c : strictEnlarge A p η =>
              ENNReal.ofReal (lpNorm p (y - c.1)))
            (a := ENNReal.ofReal η)).mp hdist_lt
        have hyb_lt : lpNorm p (y - b.1) < η :=
          (ENNReal.ofReal_lt_ofReal_iff hη).mp hb_lt
        obtain ⟨a, ha, hba_lt⟩ := b.2
        have hsum : (y - b.1) + (b.1 - a) = y - a := by abel
        have hy2 : y ∈ strictEnlarge A p (2 * η) := by
          refine ⟨a, ha, ?_⟩
          have htri' := htri (y - b.1) (b.1 - a)
          rw [hsum] at htri'
          calc
            lpNorm p (y - a) ≤ lpNorm p (y - b.1) + lpNorm p (b.1 - a) := htri'
            _ < η + η := add_lt_add hyb_lt hba_lt
            _ = 2 * η := by ring
        simpa [indicatorOne, hy2] using hg1le
      · have hgle0 : smoothG A p η y ≤ 0 := le_of_not_gt hgpos
        by_cases hy2 : y ∈ strictEnlarge A p (2 * η)
        · have hind : indicatorOne (strictEnlarge A p (2 * η)) y = 1 := by
            simp [indicatorOne, hy2]
          rw [hind]
          linarith
        · have hind : indicatorOne (strictEnlarge A p (2 * η)) y = 0 := by
            simp [indicatorOne, hy2]
          rw [hind]
          exact hgle0
  /- @proof-region region.target-node.session.99a11ed6581023aa end -/

end Statlib.Imported

