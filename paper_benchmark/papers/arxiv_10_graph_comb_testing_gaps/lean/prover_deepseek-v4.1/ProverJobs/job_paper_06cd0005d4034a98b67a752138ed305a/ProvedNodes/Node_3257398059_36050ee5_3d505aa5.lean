import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem likelihood_ratio_mem_lp_two_36050ee5 : ∀ (m k : ℕ) (μ : ℝ),
    MemLp (likelihoodRatio m k μ) (2 : ENNReal) (nullMeasure m) := by
  /- @proof-region region.target-node.session.9329ba54990f4d13 begin -/
  intro m k μ
  classical
  have hshift := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments 1 (by norm_num) 0 μ
  let gshift : ℝ → ENNReal := fun y => ENNReal.ofReal (Real.exp (μ * y - μ ^ 2 / 2))
  have hgshift : gaussianReal μ (1 : NNReal) =
      (gaussianReal 0 (1 : NNReal)).withDensity gshift := by
    have h := hshift.2.1
    simp only [Real.toNNReal_one] at h
    rw [h]
    congr 1
    funext y
    simp only [gshift]
    congr 2
    ring_nf
  have hcoord : ∀ (π : Equiv.Perm (Fin m)) (e : Edge m),
      (if e ∈ cliqueEdges m k π then gaussianReal μ (1 : NNReal)
        else gaussianReal 0 (1 : NNReal)) =
      (gaussianReal 0 (1 : NNReal)).withDensity
        (fun y => if e ∈ cliqueEdges m k π then gshift y else 1) := by
    intro π e
    by_cases he : e ∈ cliqueEdges m k π
    · simp [he, hgshift]
    · simp [he]
  have lintegral_fin_prod :
      ∀ (n : ℕ) (ν : Fin n → Measure ℝ), (∀ i, SigmaFinite (ν i)) →
      ∀ (h : Fin n → ℝ → ENNReal), (∀ i, Measurable (h i)) →
      ∫⁻ x, (∏ i, h i (x i)) ∂Measure.pi ν =
        ∏ i, ∫⁻ y, h i y ∂ν i := by
    intro n
    induction n with
    | zero =>
        intro ν hν h hh
        haveI : ∀ i, SigmaFinite (ν i) := hν
        have hpi : Measure.pi ν Set.univ = 1 := by
          simpa using (Measure.pi_pi ν (fun _ : Fin 0 => Set.univ))
        simp [hpi]
    | succ n ih =>
        intro ν hν h hh
        haveI : ∀ i, SigmaFinite (ν i) := hν
        let ν' : Fin n → Measure ℝ := fun j => ν (Fin.succ j)
        have hν' : ∀ j, SigmaFinite (ν' j) := fun j => hν (Fin.succ j)
        haveI : ∀ j, SigmaFinite (ν' j) := hν'
        let h' : Fin n → ℝ → ENNReal := fun j => h (Fin.succ j)
        have hh' : ∀ j, Measurable (h' j) := fun j => hh (Fin.succ j)
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
        let mp := measurePreserving_piFinSuccAbove ν (0 : Fin (n + 1))
        have hmap' : Measure.map
              (e : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ)) (Measure.pi ν) =
            (ν 0).prod (Measure.pi ν') := by
          simpa [ν', Fin.succAbove] using mp.map_eq
        have h1 : ∫⁻ x, (∏ i, h i (x i)) ∂Measure.pi ν =
            ∫⁻ p : ℝ × (Fin n → ℝ),
              (∏ i : Fin (n + 1), h i ((e.symm p) i)) ∂
                ((ν 0).prod (Measure.pi ν')) := by
          rw [← hmap']
          simpa [Function.comp] using
            (MeasureTheory.lintegral_map
              (μ := Measure.pi ν)
              (f := fun p : ℝ × (Fin n → ℝ) =>
                ∏ i : Fin (n + 1), h i ((e.symm p) i))
              (g := (e : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ)))
              (by fun_prop) e.measurable).symm
        have hpull :
            (fun p : ℝ × (Fin n → ℝ) =>
              (∏ i : Fin (n + 1), h i ((e.symm p) i))) =
            (fun p : ℝ × (Fin n → ℝ) =>
              h 0 p.1 * ∏ j : Fin n, h' j (p.2 j)) := by
          funext p
          rw [Fin.prod_univ_succ]
          simp [e, h', MeasurableEquiv.piFinSuccAbove]
        have h2 :
            ∫⁻ p : ℝ × (Fin n → ℝ),
              (h 0 p.1 * ∏ j : Fin n, h' j (p.2 j)) ∂
                ((ν 0).prod (Measure.pi ν')) =
            ∫⁻ y : ℝ, ∫⁻ z : Fin n → ℝ,
              h 0 y * ∏ j : Fin n, h' j (z j) ∂Measure.pi ν' ∂ν 0 := by
          simpa using (MeasureTheory.lintegral_prod (μ := ν 0)
            (ν := Measure.pi ν')
            (f := fun p : ℝ × (Fin n → ℝ) =>
              h 0 p.1 * ∏ j : Fin n, h' j (p.2 j))
            (by fun_prop))
        have h3 : ∀ y : ℝ,
            ∫⁻ z : Fin n → ℝ,
              h 0 y * ∏ j : Fin n, h' j (z j) ∂Measure.pi ν' =
            h 0 y * ∏ j : Fin n, ∫⁻ x, h' j x ∂ν' j := by
          intro y
          rw [MeasureTheory.lintegral_const_mul]
          · congr 1
            exact ih ν' hν' h' hh'
          · fun_prop
        have h4 :
            ∫⁻ y : ℝ,
              h 0 y * (∏ j : Fin n, ∫⁻ x, h' j x ∂ν' j) ∂ν 0 =
            (∫⁻ y : ℝ, h 0 y ∂ν 0) *
              (∏ j : Fin n, ∫⁻ x, h' j x ∂ν' j) := by
          simpa [mul_comm] using
            (MeasureTheory.lintegral_const_mul (μ := ν 0)
              (∏ j : Fin n, ∫⁻ x, h' j x ∂ν' j) (hh 0))
        calc
          ∫⁻ x, (∏ i, h i (x i)) ∂Measure.pi ν
              = ∫⁻ p : ℝ × (Fin n → ℝ),
                  (∏ i : Fin (n + 1), h i ((e.symm p) i)) ∂
                    ((ν 0).prod (Measure.pi ν')) := h1
          _ = ∫⁻ p : ℝ × (Fin n → ℝ),
                  (h 0 p.1 * ∏ j : Fin n, h' j (p.2 j)) ∂
                    ((ν 0).prod (Measure.pi ν')) := by rw [hpull]
          _ = ∫⁻ y : ℝ, ∫⁻ z : Fin n → ℝ,
                  h 0 y * ∏ j : Fin n, h' j (z j) ∂Measure.pi ν' ∂ν 0 := h2
          _ = ∫⁻ y : ℝ,
                  h 0 y * (∏ j : Fin n, ∫⁻ x, h' j x ∂ν' j) ∂ν 0 := by
                apply lintegral_congr
                intro y
                exact h3 y
          _ = (∫⁻ y : ℝ, h 0 y ∂ν 0) *
                  (∏ j : Fin n, ∫⁻ x, h' j x ∂ν' j) := h4
          _ = ∏ i : Fin (n + 1), ∫⁻ y, h i y ∂ν i := by
                rw [Fin.prod_univ_succ]
  have lintegral_pi_prod :
      ∀ (ν : Edge m → Measure ℝ), (∀ i, SigmaFinite (ν i)) →
      ∀ (h : Edge m → ℝ → ENNReal), (∀ i, Measurable (h i)) →
      ∫⁻ x, (∏ i, h i (x i)) ∂Measure.pi ν =
        ∏ i, ∫⁻ y, h i y ∂ν i := by
    intro ν hν h hh
    classical
    let n := Fintype.card (Edge m)
    let ev : Edge m ≃ Fin n := Fintype.equivFin (Edge m)
    let νF : Fin n → Measure ℝ := fun j => ν (ev.symm j)
    have hνF : ∀ j, SigmaFinite (νF j) := fun j => hν (ev.symm j)
    haveI : ∀ j, SigmaFinite (νF j) := hνF
    let hF : Fin n → ℝ → ENNReal := fun j => h (ev.symm j)
    have hhF : ∀ j, Measurable (hF j) := fun j => hh (ev.symm j)
    let ePi := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) ev
    let mp := measurePreserving_piCongrLeft νF ev
    have hmap' : Measure.map
          (ePi : (Edge m → ℝ) → (Fin n → ℝ)) (Measure.pi ν) =
        Measure.pi νF := by
      simpa [νF, ePi] using mp.map_eq
    have hcoord : ∀ (x : Edge m → ℝ) (j : Fin n),
        (ePi x) j = x (ev.symm j) := by
      intro x j
      have h := Equiv.piCongrLeft_apply (fun _ : Fin n => ℝ) ev x j
      simpa [ePi, MeasurableEquiv.piCongrLeft] using h
    have hpull : ∀ x : Edge m → ℝ,
        (∏ j : Fin n, hF j ((ePi x) j)) = ∏ i, h i (x i) := by
      intro x
      calc
        ∏ j : Fin n, hF j ((ePi x) j)
            = ∏ j : Fin n, h (ev.symm j) (x (ev.symm j)) := by
              apply Finset.prod_congr rfl
              intro j _
              rw [hcoord x j]
        _ = ∏ i, h i (x i) := by
              simpa using (Equiv.prod_comp ev.symm
                (fun i : Edge m => h i (x i)))
    have htransfer :
        ∫⁻ x : Edge m → ℝ, (∏ i, h i (x i)) ∂Measure.pi ν =
        ∫⁻ y : Fin n → ℝ, (∏ j, hF j (y j)) ∂Measure.pi νF := by
      have hm := MeasureTheory.lintegral_map
        (μ := Measure.pi ν)
        (f := fun y : Fin n → ℝ => ∏ j, hF j (y j))
        (g := (ePi : (Edge m → ℝ) → (Fin n → ℝ)))
        (by fun_prop) ePi.measurable
      rw [hmap'] at hm
      calc
        ∫⁻ x : Edge m → ℝ, (∏ i, h i (x i)) ∂Measure.pi ν
            = ∫⁻ x : Edge m → ℝ,
                (∏ j, hF j ((ePi x) j)) ∂Measure.pi ν := by
              apply MeasureTheory.lintegral_congr
              intro x
              exact (hpull x).symm
        _ = ∫⁻ y : Fin n → ℝ, (∏ j, hF j (y j)) ∂Measure.pi νF := hm.symm
    calc
      ∫⁻ x, (∏ i, h i (x i)) ∂Measure.pi ν
          = ∫⁻ y : Fin n → ℝ, (∏ j, hF j (y j)) ∂Measure.pi νF := htransfer
      _ = ∏ j, ∫⁻ y, hF j y ∂νF j :=
            lintegral_fin_prod n νF hνF hF hhF
      _ = ∏ i, ∫⁻ y, h i y ∂ν i := by
            simpa [hF, νF] using
              (Equiv.prod_comp ev.symm
                (fun i : Edge m => ∫⁻ y, h i y ∂ν i))
  have hcond : ∀ π : Equiv.Perm (Fin m),
      conditionalMeasure m k μ π = (nullMeasure m).withDensity
        (fun y : Edge m → ℝ => ∏ e : Edge m,
          if e ∈ cliqueEdges m k π then gshift (y e) else 1) := by
    intro π
    let g : Edge m → ℝ → ENNReal := fun e y =>
      if e ∈ cliqueEdges m k π then gshift y else 1
    have hgmeas : ∀ e : Edge m, Measurable (g e) := by
      intro e
      by_cases he : e ∈ cliqueEdges m k π
      · have hgm : Measurable gshift := by fun_prop
        simpa [g, he] using hgm
      · simpa [g, he] using (measurable_const : Measurable fun _ : ℝ => (1 : ENNReal))
    have hcoord' :
        (fun e : Edge m =>
          if e ∈ cliqueEdges m k π then gaussianReal μ (1 : NNReal)
            else gaussianReal 0 (1 : NNReal)) =
        (fun e : Edge m => (gaussianReal 0 (1 : NNReal)).withDensity (g e)) := by
      funext e
      simpa [g] using hcoord π e
    rw [conditionalMeasure, nullMeasure]
    change Measure.pi (fun e : Edge m =>
        if e ∈ cliqueEdges m k π then gaussianReal μ (1 : NNReal)
          else gaussianReal 0 (1 : NNReal)) =
      (Measure.pi (fun _ : Edge m => gaussianReal 0 (1 : NNReal))).withDensity
        (fun y : Edge m → ℝ => ∏ e : Edge m, g e (y e))
    rw [hcoord']
    have hsig : ∀ e : Edge m,
        SigmaFinite ((gaussianReal 0 (1 : NNReal)).withDensity (g e)) := by
      intro e
      rw [← congrFun hcoord' e]
      infer_instance
    haveI : ∀ e : Edge m,
        SigmaFinite ((gaussianReal 0 (1 : NNReal)).withDensity (g e)) := hsig
    refine Measure.pi_eq ?_
    intro s hs
    let φ : Edge m → ℝ → ENNReal := fun e y => (s e).indicator (g e) y
    have hφmeas : ∀ e : Edge m, Measurable (φ e) := by
      intro e
      exact (hgmeas e).indicator (hs e)
    have hrect : MeasurableSet (Set.univ.pi s) :=
      MeasurableSet.pi Set.countable_univ (fun e _ => hs e)
    have hind : (Set.univ.pi s).indicator
          (fun x : Edge m → ℝ => ∏ e : Edge m, g e (x e)) =
        (fun x : Edge m → ℝ => ∏ e : Edge m, φ e (x e)) := by
      funext x
      by_cases hx : x ∈ Set.univ.pi s
      · have hx' : ∀ e : Edge m, x e ∈ s e := by
          intro e
          exact (Set.mem_pi.mp hx) e (Set.mem_univ e)
        simp [Set.indicator, φ, hx, hx']
      · rw [Set.indicator_of_notMem hx]
        have hx' : ∃ e : Edge m, x e ∉ s e := by
          by_contra h
          push_neg at h
          apply hx
          exact Set.mem_pi.mpr (fun e _ => h e)
        obtain ⟨e, he⟩ := hx'
        rw [Finset.prod_eq_zero (Finset.mem_univ e)]
        simp [φ, Set.indicator, he]
    rw [withDensity_apply _ hrect]
    calc
      ∫⁻ x in Set.univ.pi s,
              (fun y : Edge m → ℝ => ∏ e : Edge m, g e (y e)) x ∂
            Measure.pi (fun _ : Edge m => gaussianReal 0 (1 : NNReal))
          = ∫⁻ x, (Set.univ.pi s).indicator
              (fun y : Edge m → ℝ => ∏ e : Edge m, g e (y e)) x ∂
                Measure.pi (fun _ : Edge m => gaussianReal 0 (1 : NNReal)) := by
            rw [MeasureTheory.lintegral_indicator hrect]
      _ = ∫⁻ x, (∏ e : Edge m, φ e (x e)) ∂
                Measure.pi (fun _ : Edge m => gaussianReal 0 (1 : NNReal)) := by
            rw [hind]
      _ = ∏ e : Edge m,
            ∫⁻ y, φ e y ∂gaussianReal 0 (1 : NNReal) := by
            exact lintegral_pi_prod (fun _ : Edge m => gaussianReal 0 (1 : NNReal))
              (fun _ => inferInstance) φ hφmeas
      _ = ∏ e : Edge m,
            ∫⁻ y in s e, g e y ∂gaussianReal 0 (1 : NNReal) := by
            apply Finset.prod_congr rfl
            intro e _
            exact MeasureTheory.lintegral_indicator (hs e) (g e)
      _ = ∏ e : Edge m,
            ((gaussianReal 0 (1 : NNReal)).withDensity (g e)) (s e) := by
            apply Finset.prod_congr rfl
            intro e _
            rw [withDensity_apply _ (hs e)]
  let d : Equiv.Perm (Fin m) → (Edge m → ℝ) → ℝ := fun π y =>
    ∏ e : Edge m,
      if e ∈ cliqueEdges m k π then Real.exp (μ * y e - μ ^ 2 / 2) else 1
  let F : Equiv.Perm (Fin m) → (Edge m → ℝ) → ENNReal := fun π y =>
    ∏ e : Edge m, if e ∈ cliqueEdges m k π then gshift (y e) else 1
  have hF_ofReal : ∀ (π : Equiv.Perm (Fin m)) (y : Edge m → ℝ),
      F π y = ENNReal.ofReal (d π y) := by
    intro π y
    have hterm : ∀ e : Edge m,
        (if e ∈ cliqueEdges m k π then gshift (y e) else (1 : ENNReal)) =
          ENNReal.ofReal
            (if e ∈ cliqueEdges m k π then Real.exp (μ * y e - μ ^ 2 / 2) else 1) := by
      intro e
      by_cases he : e ∈ cliqueEdges m k π
      · simp [he, gshift]
      · simp [he]
    calc
      F π y = ∏ e : Edge m,
          ENNReal.ofReal
            (if e ∈ cliqueEdges m k π then Real.exp (μ * y e - μ ^ 2 / 2) else 1) := by
            simp only [F]
            exact Finset.prod_congr rfl (fun e _ => hterm e)
      _ = ENNReal.ofReal (∏ e : Edge m,
            if e ∈ cliqueEdges m k π then Real.exp (μ * y e - μ ^ 2 / 2) else 1) := by
            rw [ENNReal.ofReal_prod_of_nonneg]
            intro e _
            by_cases he : e ∈ cliqueEdges m k π
            · simp [he, (Real.exp_pos _).le]
            · simp [he]
      _ = ENNReal.ofReal (d π y) := rfl
  have hd_nonneg : ∀ (π : Equiv.Perm (Fin m)) (y : Edge m → ℝ),
      0 ≤ d π y := by
    intro π y
    apply Finset.prod_nonneg
    intro e _
    by_cases he : e ∈ cliqueEdges m k π
    · simp [he, (Real.exp_pos _).le]
    · simp [he]
  have hdmeas : ∀ π : Equiv.Perm (Fin m), Measurable (d π) := by
    intro π
    change Measurable fun y : Edge m → ℝ => ∏ e : Edge m,
      (if e ∈ cliqueEdges m k π then Real.exp (μ * y e - μ ^ 2 / 2) else 1)
    exact Finset.measurable_prod (s := Finset.univ) (fun e _ => by
      by_cases he : e ∈ cliqueEdges m k π
      · simp only [he, if_true]
        fun_prop
      · simp only [he, if_false]
        fun_prop)
  have hgd : gshift = fun y : ℝ => ENNReal.ofReal (Real.exp (
      (1⁻¹ * (μ - 0)) * (y - 0) -
        2⁻¹ * (1⁻¹ * (μ - 0)) * (μ - 0))) := by
    funext y
    simp only [gshift]
    congr 2
    ring_nf
  have hgshift_sq :
      ∫⁻ y : ℝ, (gshift y) ^ 2 ∂gaussianReal 0 (1 : NNReal) =
        ENNReal.ofReal (Real.exp (μ ^ 2)) := by
    have h := hshift.2.2.2
    simp only [Real.toNNReal_one] at h
    rw [hgd, h]
    congr 2
    ring_nf
  have hgshift_meas : Measurable gshift := by fun_prop
  have hF_meas : ∀ π : Equiv.Perm (Fin m), Measurable (F π) := by
    intro π
    have h : Measurable fun y : Edge m → ℝ => ENNReal.ofReal (d π y) :=
      ENNReal.measurable_ofReal.comp (hdmeas π)
    simpa only [funext (hF_ofReal π)] using h
  have hF_sq_int : ∀ π : Equiv.Perm (Fin m),
      ∫⁻ y : Edge m → ℝ, (F π y) ^ 2 ∂nullMeasure m =
        ∏ e : Edge m,
          ∫⁻ x : ℝ,
            (if e ∈ cliqueEdges m k π then gshift x else (1 : ENNReal)) ^ 2
              ∂gaussianReal 0 (1 : NNReal) := by
    intro π
    rw [nullMeasure]
    have hsquare : ∀ y : Edge m → ℝ, (F π y) ^ 2 =
        ∏ e : Edge m,
          (if e ∈ cliqueEdges m k π then gshift (y e) else (1 : ENNReal)) ^ 2 := by
      intro y
      simp only [F]
      rw [Finset.prod_pow]
    rw [show (fun y : Edge m → ℝ => (F π y) ^ 2) =
        (fun y : Edge m → ℝ => ∏ e : Edge m,
          (if e ∈ cliqueEdges m k π then gshift (y e) else (1 : ENNReal)) ^ 2) by
      funext y
      exact hsquare y]
    exact lintegral_pi_prod (fun _ : Edge m => gaussianReal 0 (1 : NNReal))
      (fun _ => inferInstance)
      (fun e x => (if e ∈ cliqueEdges m k π then gshift x else (1 : ENNReal)) ^ 2)
      (fun e => by
        by_cases he : e ∈ cliqueEdges m k π
        · simp only [he, if_true]
          exact hgshift_meas.pow_const 2
        · simp only [he, if_false]
          exact measurable_const)
  have hF_sq_ne_top : ∀ π : Equiv.Perm (Fin m),
      ∫⁻ y : Edge m → ℝ, (F π y) ^ 2 ∂nullMeasure m ≠ ⊤ := by
    intro π
    rw [hF_sq_int π]
    have hcoord : ∀ e : Edge m,
        ∫⁻ x : ℝ,
          (if e ∈ cliqueEdges m k π then gshift x else (1 : ENNReal)) ^ 2
            ∂gaussianReal 0 (1 : NNReal) =
        if e ∈ cliqueEdges m k π then ENNReal.ofReal (Real.exp (μ ^ 2)) else 1 := by
      intro e
      by_cases he : e ∈ cliqueEdges m k π
      · simp [he, hgshift_sq]
      · simp [he]
    simp_rw [hcoord]
    apply ENNReal.prod_ne_top
    intro e _
    split_ifs <;> simp
  have hd_sq_integrable : ∀ π : Equiv.Perm (Fin m),
      Integrable (fun y : Edge m → ℝ => (d π y) ^ 2) (nullMeasure m) := by
    intro π
    have hnormfun : (fun y : Edge m → ℝ => ENNReal.ofReal ‖(d π y) ^ 2‖) =
        (fun y : Edge m → ℝ => (F π y) ^ 2) := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (d π y))]
      rw [hF_ofReal]
      simp only [pow_two]
      rw [ENNReal.ofReal_mul (hd_nonneg π y)]
    have hfin : HasFiniteIntegral (fun y : Edge m → ℝ => (d π y) ^ 2)
        (nullMeasure m) := by
      rw [hasFiniteIntegral_iff_norm]
      rw [hnormfun]
      exact lt_top_iff_ne_top.mpr (hF_sq_ne_top π)
    have hmeas_sq : Measurable fun y : Edge m → ℝ => (d π y) ^ 2 := by
      fun_prop
    exact ⟨hmeas_sq.aestronglyMeasurable, hfin⟩
  have hd_memLp : ∀ π : Equiv.Perm (Fin m),
      MemLp (d π) 2 (nullMeasure m) := by
    intro π
    exact (MeasureTheory.memLp_two_iff_integrable_sq
      ((hdmeas π).aestronglyMeasurable)).2 (hd_sq_integrable π)
  let r : ENNReal := (Fintype.card (Equiv.Perm (Fin m)) : ENNReal)⁻¹
  have hcondF : ∀ π : Equiv.Perm (Fin m),
      conditionalMeasure m k μ π = (nullMeasure m).withDensity (F π) := by
    intro π
    simpa [F] using hcond π
  have hsum_meas : ∀ s : Finset (Equiv.Perm (Fin m)),
      Measurable fun y : Edge m → ℝ => ∑ π ∈ s, F π y := by
    intro s
    exact Finset.measurable_sum (s := s) (fun π _ => hF_meas π)
  have hwith_sum : ∀ s : Finset (Equiv.Perm (Fin m)),
      (∑ π ∈ s, conditionalMeasure m k μ π) =
        (nullMeasure m).withDensity (fun y : Edge m → ℝ => ∑ π ∈ s, F π y) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | insert π s hπ ih =>
        rw [Finset.sum_insert hπ, ih, hcondF π]
        have hadd := MeasureTheory.withDensity_add_right (μ := nullMeasure m)
          (f := F π) (g := fun y : Edge m → ℝ => ∑ π' ∈ s, F π' y)
          (hsum_meas s)
        rw [← hadd]
        congr 1
        funext y
        rw [Finset.sum_insert hπ]
        rfl
  have hmix_eq : mixtureMeasure m k μ = (nullMeasure m).withDensity
      (fun y : Edge m → ℝ =>
        r * ∑ π : Equiv.Perm (Fin m), F π y) := by
    rw [mixtureMeasure]
    have hsum' : (∑ π : Equiv.Perm (Fin m), conditionalMeasure m k μ π) =
        (nullMeasure m).withDensity
          (fun y : Edge m → ℝ => ∑ π : Equiv.Perm (Fin m), F π y) := by
      simpa using hwith_sum Finset.univ
    rw [hsum']
    change r • (nullMeasure m).withDensity
        (fun y : Edge m → ℝ => ∑ π : Equiv.Perm (Fin m), F π y) =
      (nullMeasure m).withDensity
        (r • (fun y : Edge m → ℝ => ∑ π : Equiv.Perm (Fin m), F π y))
    rw [MeasureTheory.withDensity_smul r (hsum_meas Finset.univ)]
  haveI : SigmaFinite (nullMeasure m) := by
    rw [nullMeasure]
    infer_instance
  have hFmix_meas : Measurable fun y : Edge m → ℝ =>
      r * ∑ π : Equiv.Perm (Fin m), F π y :=
    measurable_const.mul (hsum_meas Finset.univ)
  have hrn : Measure.rnDeriv (mixtureMeasure m k μ) (nullMeasure m) =ᵐ[nullMeasure m]
      (fun y : Edge m → ℝ => r * ∑ π : Equiv.Perm (Fin m), F π y) := by
    rw [hmix_eq]
    exact Measure.rnDeriv_withDensity (nullMeasure m) hFmix_meas
  have hlr_toReal : likelihoodRatio m k μ =ᵐ[nullMeasure m]
      (fun y : Edge m → ℝ =>
        (r * ∑ π : Equiv.Perm (Fin m), F π y).toReal) := by
    filter_upwards [hrn] with y hy
    simp [likelihoodRatio, hy]
  have h_toReal : ∀ y : Edge m → ℝ,
      (r * ∑ π : Equiv.Perm (Fin m), F π y).toReal =
        r.toReal * ∑ π : Equiv.Perm (Fin m), d π y := by
    intro y
    rw [ENNReal.toReal_mul]
    congr 1
    calc
      (∑ π : Equiv.Perm (Fin m), F π y).toReal =
          ∑ π : Equiv.Perm (Fin m), (F π y).toReal := by
            apply ENNReal.toReal_sum
            intro π _
            rw [hF_ofReal]
            simp
      _ = ∑ π : Equiv.Perm (Fin m), d π y := by
            apply Finset.sum_congr rfl
            intro π _
            rw [hF_ofReal, ENNReal.toReal_ofReal (hd_nonneg π y)]
  let H : (Edge m → ℝ) → ℝ := fun y =>
    r.toReal * ∑ π : Equiv.Perm (Fin m), d π y
  have hlr_H : likelihoodRatio m k μ =ᵐ[nullMeasure m] H := by
    filter_upwards [hlr_toReal] with y hy
    rw [hy, h_toReal y]
  have hsum_memLp : MemLp
      (fun y : Edge m → ℝ => ∑ π : Equiv.Perm (Fin m), d π y)
      2 (nullMeasure m) := by
    simpa using (MeasureTheory.memLp_finset_sum (Finset.univ)
      (fun π _ => hd_memLp π))
  have hH_memLp : MemLp H 2 (nullMeasure m) := by
    exact hsum_memLp.const_mul r.toReal
  exact hH_memLp.ae_eq hlr_H.symm
  /- @proof-region region.target-node.session.9329ba54990f4d13 end -/

end Statlib.Imported

