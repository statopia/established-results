import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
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
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem product_radon_nikodym_law_transport_ed2dea15 : ∀ {Omega1 Omega2 Omega1p Omega2p : Type*}
    [MeasurableSpace Omega1] [MeasurableSpace Omega2]
    [MeasurableSpace Omega1p] [MeasurableSpace Omega2p]
    (P1 Q1 : Measure Omega1) (P2 Q2 : Measure Omega2)
    (R1 S1 : Measure Omega1p) (R2 S2 : Measure Omega2p)
    (Qs1 : Measure Omega1) (Qs2 : Measure Omega2)
    (Ss1 : Measure Omega1p) (Ss2 : Measure Omega2p)
    (L1 : Omega1 → ℝ≥0∞) (L2 : Omega2 → ℝ≥0∞)
    (L1p : Omega1p → ℝ≥0∞) (L2p : Omega2p → ℝ≥0∞)
    (hP1 : IsProbabilityMeasure P1) (hQ1 : IsProbabilityMeasure Q1)
    (hP2 : IsProbabilityMeasure P2) (hQ2 : IsProbabilityMeasure Q2)
    (hR1 : IsProbabilityMeasure R1) (hS1 : IsProbabilityMeasure S1)
    (hR2 : IsProbabilityMeasure R2) (hS2 : IsProbabilityMeasure S2)
    (hQs1_fin : IsFiniteMeasure Qs1) (hQs2_fin : IsFiniteMeasure Qs2)
    (hSs1_fin : IsFiniteMeasure Ss1) (hSs2_fin : IsFiniteMeasure Ss2)
    (hL1_meas : Measurable L1) (hL2_meas : Measurable L2)
    (hL1p_meas : Measurable L1p) (hL2p_meas : Measurable L2p)
    (hL1_fin : Filter.Eventually (fun x => L1 x < ⊤) (MeasureTheory.ae P1))
    (hL2_fin : Filter.Eventually (fun x => L2 x < ⊤) (MeasureTheory.ae P2))
    (hL1p_fin : Filter.Eventually (fun x => L1p x < ⊤) (MeasureTheory.ae R1))
    (hL2p_fin : Filter.Eventually (fun x => L2p x < ⊤) (MeasureTheory.ae R2))
    (hQ1_decomp : Q1 = Qs1 + P1.withDensity L1)
    (hQ2_decomp : Q2 = Qs2 + P2.withDensity L2)
    (hS1_decomp : S1 = Ss1 + R1.withDensity L1p)
    (hS2_decomp : S2 = Ss2 + R2.withDensity L2p)
    (hQs1_sing : MeasureTheory.Measure.MutuallySingular Qs1 P1)
    (hQs2_sing : MeasureTheory.Measure.MutuallySingular Qs2 P2)
    (hSs1_sing : MeasureTheory.Measure.MutuallySingular Ss1 R1)
    (hSs2_sing : MeasureTheory.Measure.MutuallySingular Ss2 R2)
    (hQs_mass1 : Qs1 Set.univ = Ss1 Set.univ)
    (hQs_mass2 : Qs2 Set.univ = Ss2 Set.univ)
    (hLaw1 : MeasureTheory.Measure.map L1 P1 = MeasureTheory.Measure.map L1p R1)
    (hLaw2 : MeasureTheory.Measure.map L2 P2 = MeasureTheory.Measure.map L2p R2),
    ∃ (Qs12 : Measure (Omega1 × Omega2))
      (Ss12 : Measure (Omega1p × Omega2p))
      (L12 : Omega1 × Omega2 → ℝ≥0∞)
      (L12p : Omega1p × Omega2p → ℝ≥0∞),
      IsFiniteMeasure Qs12 ∧
      IsFiniteMeasure Ss12 ∧
      Measurable L12 ∧
      Measurable L12p ∧
      (∀ᵐ x ∂(MeasureTheory.Measure.prod P1 P2), L12 x < ⊤) ∧
      (∀ᵐ x ∂(MeasureTheory.Measure.prod R1 R2), L12p x < ⊤) ∧
      (MeasureTheory.Measure.prod Q1 Q2 =
        Qs12 + (MeasureTheory.Measure.prod P1 P2).withDensity L12) ∧
      (MeasureTheory.Measure.prod S1 S2 =
        Ss12 + (MeasureTheory.Measure.prod R1 R2).withDensity L12p) ∧
      MeasureTheory.Measure.MutuallySingular Qs12 (MeasureTheory.Measure.prod P1 P2) ∧
      MeasureTheory.Measure.MutuallySingular Ss12 (MeasureTheory.Measure.prod R1 R2) ∧
      Qs12 Set.univ = Ss12 Set.univ ∧
      (MeasureTheory.Measure.map L12 (MeasureTheory.Measure.prod P1 P2) =
        MeasureTheory.Measure.map L12p (MeasureTheory.Measure.prod R1 R2)) := by
  /- @proof-region region.target-node.session.3ae24f051a10758e begin -/
  intro Omega1 Omega2 Omega1p Omega2p _ _ _ _ P1 Q1 P2 Q2 R1 S1 R2 S2
    Qs1 Qs2 Ss1 Ss2 L1 L2 L1p L2p
    hP1 hQ1 hP2 hQ2 hR1 hS1 hR2 hS2
    hQs1_fin hQs2_fin hSs1_fin hSs2_fin
    hL1_meas hL2_meas hL1p_meas hL2p_meas
    hL1_fin hL2_fin hL1p_fin hL2p_fin
    hQ1_decomp hQ2_decomp hS1_decomp hS2_decomp
    hQs1_sing hQs2_sing hSs1_sing hSs2_sing
    hQs_mass1 hQs_mass2 hLaw1 hLaw2
  let μ1 := P1.withDensity L1
  let μ2 := P2.withDensity L2
  let μ1p := R1.withDensity L1p
  let μ2p := R2.withDensity L2p
  let Qs12 : Measure (Omega1 × Omega2) := Qs1.prod Q2 + μ1.prod Qs2
  let Ss12 : Measure (Omega1p × Omega2p) := Ss1.prod S2 + μ1p.prod Ss2
  let L12 : Omega1 × Omega2 → ℝ≥0∞ := fun x => L1 x.1 * L2 x.2
  let L12p : Omega1p × Omega2p → ℝ≥0∞ := fun x => L1p x.1 * L2p x.2
  have hL12_meas : Measurable L12 :=
    (hL1_meas.comp measurable_fst).mul (hL2_meas.comp measurable_snd)
  have hL12p_meas : Measurable L12p :=
    (hL1p_meas.comp measurable_fst).mul (hL2p_meas.comp measurable_snd)
  haveI : IsProbabilityMeasure P1 := hP1
  haveI : IsProbabilityMeasure Q1 := hQ1
  haveI : IsProbabilityMeasure P2 := hP2
  haveI : IsProbabilityMeasure Q2 := hQ2
  haveI : IsProbabilityMeasure R1 := hR1
  haveI : IsProbabilityMeasure S1 := hS1
  haveI : IsProbabilityMeasure R2 := hR2
  haveI : IsProbabilityMeasure S2 := hS2
  haveI : IsFiniteMeasure Qs1 := hQs1_fin
  haveI : IsFiniteMeasure Qs2 := hQs2_fin
  haveI : IsFiniteMeasure Ss1 := hSs1_fin
  haveI : IsFiniteMeasure Ss2 := hSs2_fin
  have hQ1top : Q1 Set.univ < ⊤ := measure_lt_top Q1 Set.univ
  rw [hQ1_decomp] at hQ1top
  have hsum1 : Qs1 Set.univ + μ1 Set.univ < ⊤ := by
    simpa only [μ1, Measure.coe_add, Pi.add_apply] using hQ1top
  have hμ1_fin : IsFiniteMeasure μ1 := by
    rw [isFiniteMeasure_iff]
    exact (ENNReal.add_lt_top.mp hsum1).2
  have hQ2top : Q2 Set.univ < ⊤ := measure_lt_top Q2 Set.univ
  rw [hQ2_decomp] at hQ2top
  have hsum2 : Qs2 Set.univ + μ2 Set.univ < ⊤ := by
    simpa only [μ2, Measure.coe_add, Pi.add_apply] using hQ2top
  have hμ2_fin : IsFiniteMeasure μ2 := by
    rw [isFiniteMeasure_iff]
    exact (ENNReal.add_lt_top.mp hsum2).2
  have hS1top : S1 Set.univ < ⊤ := measure_lt_top S1 Set.univ
  rw [hS1_decomp] at hS1top
  have hsum1p : Ss1 Set.univ + μ1p Set.univ < ⊤ := by
    simpa only [μ1p, Measure.coe_add, Pi.add_apply] using hS1top
  have hμ1p_fin : IsFiniteMeasure μ1p := by
    rw [isFiniteMeasure_iff]
    exact (ENNReal.add_lt_top.mp hsum1p).2
  have hS2top : S2 Set.univ < ⊤ := measure_lt_top S2 Set.univ
  rw [hS2_decomp] at hS2top
  have hsum2p : Ss2 Set.univ + μ2p Set.univ < ⊤ := by
    simpa only [μ2p, Measure.coe_add, Pi.add_apply] using hS2top
  have hμ2p_fin : IsFiniteMeasure μ2p := by
    rw [isFiniteMeasure_iff]
    exact (ENNReal.add_lt_top.mp hsum2p).2
  haveI : IsFiniteMeasure μ1 := hμ1_fin
  haveI : IsFiniteMeasure μ2 := hμ2_fin
  haveI : IsFiniteMeasure μ1p := hμ1p_fin
  haveI : IsFiniteMeasure μ2p := hμ2p_fin
  have hL12_fin : ∀ᵐ z ∂(Measure.prod P1 P2), L12 z < ⊤ := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt hL12_meas measurable_const)]
    filter_upwards [hL1_fin] with x hx
    filter_upwards [hL2_fin] with y hy
    exact ENNReal.mul_lt_top hx hy
  have hL12p_fin : ∀ᵐ z ∂(Measure.prod R1 R2), L12p z < ⊤ := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt hL12p_meas measurable_const)]
    filter_upwards [hL1p_fin] with x hx
    filter_upwards [hL2p_fin] with y hy
    exact ENNReal.mul_lt_top hx hy
  have hwith1 : (Measure.prod P1 P2).withDensity L12 = μ1.prod μ2 := by
    dsimp [L12, μ1, μ2]
    exact (prod_withDensity hL1_meas hL2_meas).symm
  have hwith1p : (Measure.prod R1 R2).withDensity L12p = μ1p.prod μ2p := by
    dsimp [L12p, μ1p, μ2p]
    exact (prod_withDensity hL1p_meas hL2p_meas).symm
  have hQprod : Measure.prod Q1 Q2 = Qs12 + μ1.prod μ2 := by
    dsimp [Qs12]
    rw [hQ1_decomp, hQ2_decomp]
    simp only [Measure.add_prod, Measure.prod_add]
    abel
  have hSprod : Measure.prod S1 S2 = Ss12 + μ1p.prod μ2p := by
    dsimp [Ss12]
    rw [hS1_decomp, hS2_decomp]
    simp only [Measure.add_prod, Measure.prod_add]
    abel
  have hprod1_sing : (Qs1.prod Q2) ⟂ₘ (Measure.prod P1 P2) := by
    let N1 := hQs1_sing.nullSet
    refine ⟨N1 ×ˢ Set.univ, ?_, ?_, ?_⟩
    · exact hQs1_sing.measurableSet_nullSet.prod MeasurableSet.univ
    · rw [Measure.prod_prod, hQs1_sing.measure_nullSet, zero_mul]
    · have hcompl : (N1 ×ˢ (Set.univ : Set Omega2))ᶜ = N1ᶜ ×ˢ Set.univ := by
        ext z
        simp
      rw [hcompl, Measure.prod_prod, hQs1_sing.measure_compl_nullSet, zero_mul]
  have hprod2_sing : (μ1.prod Qs2) ⟂ₘ (Measure.prod P1 P2) := by
    let N2 := hQs2_sing.nullSet
    refine ⟨Set.univ ×ˢ N2, ?_, ?_, ?_⟩
    · exact MeasurableSet.univ.prod hQs2_sing.measurableSet_nullSet
    · rw [Measure.prod_prod, hQs2_sing.measure_nullSet, mul_zero]
    · have hcompl : ((Set.univ : Set Omega1) ×ˢ N2)ᶜ = Set.univ ×ˢ N2ᶜ := by
        ext z
        simp
      rw [hcompl, Measure.prod_prod, hQs2_sing.measure_compl_nullSet, mul_zero]
  have hQs12_sing : Qs12 ⟂ₘ (Measure.prod P1 P2) := by
    simpa only [Qs12] using hprod1_sing.add_left hprod2_sing
  have hSprod1_sing : (Ss1.prod S2) ⟂ₘ (Measure.prod R1 R2) := by
    let N1 := hSs1_sing.nullSet
    refine ⟨N1 ×ˢ Set.univ, ?_, ?_, ?_⟩
    · exact hSs1_sing.measurableSet_nullSet.prod MeasurableSet.univ
    · rw [Measure.prod_prod, hSs1_sing.measure_nullSet, zero_mul]
    · have hcompl : (N1 ×ˢ (Set.univ : Set Omega2p))ᶜ = N1ᶜ ×ˢ Set.univ := by
        ext z
        simp
      rw [hcompl, Measure.prod_prod, hSs1_sing.measure_compl_nullSet, zero_mul]
  have hSprod2_sing : (μ1p.prod Ss2) ⟂ₘ (Measure.prod R1 R2) := by
    let N2 := hSs2_sing.nullSet
    refine ⟨Set.univ ×ˢ N2, ?_, ?_, ?_⟩
    · exact MeasurableSet.univ.prod hSs2_sing.measurableSet_nullSet
    · rw [Measure.prod_prod, hSs2_sing.measure_nullSet, mul_zero]
    · have hcompl : ((Set.univ : Set Omega1p) ×ˢ N2)ᶜ = Set.univ ×ˢ N2ᶜ := by
        ext z
        simp
      rw [hcompl, Measure.prod_prod, hSs2_sing.measure_compl_nullSet, mul_zero]
  have hSs12_sing : Ss12 ⟂ₘ (Measure.prod R1 R2) := by
    simpa only [Ss12] using hSprod1_sing.add_left hSprod2_sing
  have hQs12_fin : IsFiniteMeasure Qs12 := inferInstance
  have hSs12_fin : IsFiniteMeasure Ss12 := inferInstance

  have hsumQ1 : Qs1 Set.univ + μ1 Set.univ = 1 := by
    have h := congrArg (fun m : Measure Omega1 => m Set.univ) hQ1_decomp
    simpa only [μ1, Measure.coe_add, Pi.add_apply, measure_univ] using h.symm
  have hsumS1 : Ss1 Set.univ + μ1p Set.univ = 1 := by
    have h := congrArg (fun m : Measure Omega1p => m Set.univ) hS1_decomp
    simpa only [μ1p, Measure.coe_add, Pi.add_apply, measure_univ] using h.symm
  rw [← hQs_mass1] at hsumS1
  have hμ1_mass : μ1 Set.univ = μ1p Set.univ := by
    have heq : μ1 Set.univ + Qs1 Set.univ = μ1p Set.univ + Qs1 Set.univ := by
      rw [add_comm (μ1 Set.univ) (Qs1 Set.univ),
        add_comm (μ1p Set.univ) (Qs1 Set.univ)]
      exact hsumQ1.trans hsumS1.symm
    have hne : Qs1 Set.univ ≠ ⊤ := ne_of_lt (measure_lt_top Qs1 Set.univ)
    exact (ENNReal.add_left_inj hne).mp heq
  have hQs1Q2_univ : (Qs1.prod Q2) Set.univ = Qs1 Set.univ := by
    have h := Measure.prod_prod (μ := Qs1) (ν := Q2) Set.univ Set.univ
    rw [show (Set.univ : Set (Omega1 × Omega2)) = Set.univ ×ˢ Set.univ by ext z; simp]
    simpa only [measure_univ, mul_one] using h
  have hμ1Qs2_univ : (μ1.prod Qs2) Set.univ = μ1 Set.univ * Qs2 Set.univ := by
    have h := Measure.prod_prod (μ := μ1) (ν := Qs2) Set.univ Set.univ
    simpa using h
  have hQs12_univ : Qs12 Set.univ = Qs1 Set.univ + μ1 Set.univ * Qs2 Set.univ := by
    calc
      Qs12 Set.univ = (Qs1.prod Q2) Set.univ + (μ1.prod Qs2) Set.univ := by
        simp only [Qs12, Measure.coe_add, Pi.add_apply]
      _ = Qs1 Set.univ + μ1 Set.univ * Qs2 Set.univ := by
        rw [hQs1Q2_univ, hμ1Qs2_univ]
  have hSs1S2_univ : (Ss1.prod S2) Set.univ = Ss1 Set.univ := by
    have h := Measure.prod_prod (μ := Ss1) (ν := S2) Set.univ Set.univ
    rw [show (Set.univ : Set (Omega1p × Omega2p)) = Set.univ ×ˢ Set.univ by ext z; simp]
    simpa only [measure_univ, mul_one] using h
  have hμ1pSs2_univ : (μ1p.prod Ss2) Set.univ = μ1p Set.univ * Ss2 Set.univ := by
    have h := Measure.prod_prod (μ := μ1p) (ν := Ss2) Set.univ Set.univ
    simpa using h
  have hSs12_univ : Ss12 Set.univ = Ss1 Set.univ + μ1p Set.univ * Ss2 Set.univ := by
    calc
      Ss12 Set.univ = (Ss1.prod S2) Set.univ + (μ1p.prod Ss2) Set.univ := by
        simp only [Ss12, Measure.coe_add, Pi.add_apply]
      _ = Ss1 Set.univ + μ1p Set.univ * Ss2 Set.univ := by
        rw [hSs1S2_univ, hμ1pSs2_univ]
  have hmass_eq : Qs12 Set.univ = Ss12 Set.univ := by
    rw [hQs12_univ, hSs12_univ, ← hQs_mass1, ← hQs_mass2, ← hμ1_mass]
  let mul : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ := fun z => z.1 * z.2
  have hmul_meas : Measurable mul := measurable_fst.mul measurable_snd
  have hpair_meas : Measurable (Prod.map L1 L2) := hL1_meas.prodMap hL2_meas
  have hpairp_meas : Measurable (Prod.map L1p L2p) := hL1p_meas.prodMap hL2p_meas
  have hmap1 : Measure.map L12 (Measure.prod P1 P2) =
      Measure.map mul ((Measure.map L1 P1).prod (Measure.map L2 P2)) := by
    rw [show L12 = mul ∘ Prod.map L1 L2 from rfl]
    rw [← Measure.map_map hmul_meas hpair_meas]
    rw [← Measure.map_prod_map P1 P2 hL1_meas hL2_meas]
  have hmap1p : Measure.map L12p (Measure.prod R1 R2) =
      Measure.map mul ((Measure.map L1p R1).prod (Measure.map L2p R2)) := by
    rw [show L12p = mul ∘ Prod.map L1p L2p from rfl]
    rw [← Measure.map_map hmul_meas hpairp_meas]
    rw [← Measure.map_prod_map R1 R2 hL1p_meas hL2p_meas]
  have hmap_eq : Measure.map L12 (Measure.prod P1 P2) =
      Measure.map L12p (Measure.prod R1 R2) := by
    rw [hmap1, hmap1p, hLaw1, hLaw2]


  refine ⟨Qs12, Ss12, L12, L12p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hQs12_fin
  · exact hSs12_fin
  · exact hL12_meas
  · exact hL12p_meas
  · exact hL12_fin
  · exact hL12p_fin
  · rw [hwith1]
    exact hQprod
  · rw [hwith1p]
    exact hSprod
  · exact hQs12_sing
  · exact hSs12_sing
  · exact hmass_eq
  · exact hmap_eq
  /- @proof-region region.target-node.session.3ae24f051a10758e end -/

end Statlib.Imported

