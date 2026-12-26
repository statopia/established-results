import Lean
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.ExternalNodes.Node_c3a6580c25814193bc12
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.Vocabulary
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.ProvedNodes
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.Base

namespace PaperProofTasks.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped Topology

theorem Theorem_3_14
    {Ω : Type*} [MeasurableSpace Ω]
    (p : ℕ → ℕ) (s : ℕ → ℕ)
    (μ : (n : ℕ) → (Fin (p n) → ℝ) → Measure Ω)
    (ell : (n : ℕ) → Ω → ℝ → (Fin (p n) → ℝ) → ℝ)
    (paramSpace : (n : ℕ) → Set (ℝ × (Fin (p n) → ℝ)))
    (penalty : (n : ℕ) → (ℝ × (Fin (p n) → ℝ)) → ℝ)
    (lamPrime : ℕ → ℝ)
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ)
    (hatTheta : (n : ℕ) → Ω → ℝ)
    (hatGamma : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (hatW : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (info : (n : ℕ) → (Fin (p n) → ℝ) → InfoMatrix (p n))
    (hProb : ∀ n γ, IsProbabilityMeasure (μ n γ))
    (hSparse : Tendsto (fun n : ℕ => (s n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hParam : ∀ n γStar, γStar ∈ Theta0 p s n → (0, γStar) ∈ paramSpace n)
    (hSmooth : ∀ n γStar, γStar ∈ Theta0 p s n →
      ∀ᵐ ω ∂(μ n γStar),
        ContDiff ℝ 2 (fun z : ℝ × (Fin (p n) → ℝ) => ell n ω z.1 z.2))
    (hInfo : ∀ n γStar, γStar ∈ Theta0 p s n →
      IsUnit (info n γStar).gg.det ∧
      Integrable (fun ω => dThetaTheta (ell n ω) 0 γStar) (μ n γStar) ∧
      MeasureTheory.integral (μ n γStar) (fun ω => dThetaTheta (ell n ω) 0 γStar)
        = (info n γStar).tt ∧
      (∀ j : Fin (p n),
        Integrable (fun ω => dThetaGamma (ell n ω) 0 γStar j) (μ n γStar) ∧
        Integrable (fun ω => dGammaTheta (ell n ω) 0 γStar j) (μ n γStar) ∧
        MeasureTheory.integral (μ n γStar) (fun ω => dThetaGamma (ell n ω) 0 γStar j)
          = (info n γStar).tg j ∧
        MeasureTheory.integral (μ n γStar) (fun ω => dGammaTheta (ell n ω) 0 γStar j)
          = (info n γStar).tg j) ∧
      (∀ i j : Fin (p n),
        Integrable (fun ω => dGammaGamma (ell n ω) 0 γStar i j) (μ n γStar) ∧
        MeasureTheory.integral (μ n γStar) (fun ω => dGammaGamma (ell n ω) 0 γStar i j)
          = (info n γStar).gg i j))
    (hEst : ∀ n ω,
      (hatTheta n ω, hatGamma n ω) ∈ paramSpace n ∧
      (∀ z ∈ paramSpace n,
        ell n ω (hatTheta n ω) (hatGamma n ω) + penalty n (hatTheta n ω, hatGamma n ω)
          ≤ ell n ω z.1 z.2 + penalty n z) ∧
      ‖rowDiff (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)‖ ≤ lamPrime n ∧
      (∀ u : Fin (p n) → ℝ,
        ‖rowDiff (ell n ω) (hatTheta n ω) (hatGamma n ω) u‖ ≤ lamPrime n →
        Statlib.HighDim.Vocabulary.l1Norm (hatW n ω)
          ≤ Statlib.HighDim.Vocabulary.l1Norm u))
    (hRates : Tendsto eta1 atTop (𝓝 0) ∧ Tendsto eta2 atTop (𝓝 0) ∧
      Tendsto eta3 atTop (𝓝 0) ∧ Tendsto eta4 atTop (𝓝 0) ∧
      Tendsto eta5 atTop (𝓝 0))
    (hMeas :
      (∀ n, Measurable (hatTheta n)) ∧
      (∀ n, Measurable (hatGamma n)) ∧
      (∀ n, Measurable (hatW n)) ∧
      (∀ n, Measurable (fun ω =>
        hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω))) ∧
      (∀ n, Measurable (fun ω =>
        hatS0 (ell n ω) (hatGamma n ω) (hatW n ω))) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n →
        Measurable (fun ω => dTheta (ell n ω) 0 γStar)) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ j : Fin (p n),
        Measurable (fun ω => dGamma (ell n ω) 0 γStar j)) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n →
        Measurable (fun ω => dThetaTheta (ell n ω) 0 γStar)) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ j : Fin (p n),
        Measurable (fun ω => dThetaGamma (ell n ω) 0 γStar j)) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ j : Fin (p n),
        Measurable (fun ω => dGammaTheta (ell n ω) 0 γStar j)) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ i j : Fin (p n),
        Measurable (fun ω => dGammaGamma (ell n ω) 0 γStar i j)) ∧
      (∀ n γStar c, γStar ∈ Theta0 p s n →
        MeasurableSet {ω | evF1 c (hatGamma n ω) γStar} ∧
        MeasurableSet {ω | evF2 c (hatW n ω) (info n γStar)} ∧
        MeasurableSet {ω | evF3 c (ell n ω) γStar} ∧
        MeasurableSet {ω | evF4 c (ell n ω) (hatGamma n ω) γStar (hatW n ω)} ∧
        MeasurableSet
          {ω | evF5 c (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γStar)}) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ t : ℝ,
        MeasurableSet {ω | centralizedScore n (ell n ω) γStar (info n γStar) ≤ t}))
    (hUniform : ∃ C1 C2 C3 C4 C5 : ℝ,
      0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧ 0 < C5 ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real {ω | evF1 (C1 * eta1 n) (hatGamma n ω) γStar}) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real
          {ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γStar)}) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real {ω | evF3 (C3 * eta3 n) (ell n ω) γStar}) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real
          {ω | evF4 (C4 * eta4 n) (ell n ω) (hatGamma n ω) γStar (hatW n ω)}) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real
          {ω | evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω)
            (info n γStar)}))
    (hCLT : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n → ∀ t : ℝ,
      |(μ n γStar).real
          {ω | centralizedScore n (ell n ω) γStar (info n γStar) ≤ t}
        - gaussCDF t| < ε)
    (hIbound : ∃ C' : ℝ,
      0 < C' ∧ ∀ n γStar, γStar ∈ Theta0 p s n → C' ≤ Ipartial (info n γStar))
    (hRate1 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
      |Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γStar)) * eta5 n| < ε)
    (hRate2 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
      |eta2 n * ‖(info n γStar).tg‖| < ε)
    (hRate3 : Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n))
      atTop (𝓝 0))
    : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n → ∀ t : ℝ,
        |(μ n γStar).real
            {ω | hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) ≤ t}
          - gaussCDF t| < ε
:= by
  /- @proof-region region.root.f24ab6e06876 begin -/
  intro ε hε
  let infoP : (n : ℕ) → (Fin (p n) → ℝ) → _root_.PaperProofTasks.job_paper_0a565700c25942ebb317cb116b1f2d12.Statlib.Imported.InfoMatrix (p n) :=
    fun n γ => { tt := (info n γ).tt, tg := (info n γ).tg, gg := (info n γ).gg }
  rcases hUniform with ⟨C1, C2, C3, C4, C5, hC1, hC2, hC3, hC4, hC5, hU1, hU2, hU3, hU4, hU5⟩
  let P := _root_.PaperProofTasks.job_paper_0a565700c25942ebb317cb116b1f2d12.Statlib.Imported.paper_0a565700c25942ebb317cb116b1f2d12 (Ω := Ω) p s μ ell paramSpace penalty lamPrime eta1 eta2 eta3 eta4 hatTheta hatGamma hatW infoP
  let hPaper := P hProb hSparse hParam hSmooth hInfo hEst
    ⟨hRates.1, hRates.2.1, hRates.2.2.1, hRates.2.2.2.1⟩
    ⟨hMeas.1, hMeas.2.1, hMeas.2.2.1,
      hMeas.2.2.2.2.1, hMeas.2.2.2.2.2.1, hMeas.2.2.2.2.2.2.1,
      hMeas.2.2.2.2.2.2.2.2.1, hMeas.2.2.2.2.2.2.2.2.2.2.1,
      fun n γStar c hγStar =>
        ⟨(hMeas.2.2.2.2.2.2.2.2.2.2.2.1 n γStar c hγStar).1,
         (hMeas.2.2.2.2.2.2.2.2.2.2.2.1 n γStar c hγStar).2.1,
         (hMeas.2.2.2.2.2.2.2.2.2.2.2.1 n γStar c hγStar).2.2.1,
         (hMeas.2.2.2.2.2.2.2.2.2.2.2.1 n γStar c hγStar).2.2.2.1⟩,
      hMeas.2.2.2.2.2.2.2.2.2.2.2.2⟩
    ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hU1, hU2, hU3, hU4⟩
    hCLT hIbound
  have hA1 := hPaper.1
  have hA2 := hPaper.2 hRate3
  rcases hA1 with ⟨Cpaper, hCpaper, hA1bound⟩
  have hPartial : ∃ e : ℕ → ℝ, (∀ n : ℕ, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n → ∀ ω : Ω,
        evF2 (C2 * eta2 n) (hatW n ω) (info n γ) →
        evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ) →
        |hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
          - Ipartial (info n γ)| ≤ e n := by
    have extract : ∀ (q : (n : ℕ) → (Fin (p n) → ℝ) → ℝ),
        (∀ k : ℕ, ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
          |q n γ| < (1 : ℝ) / (k + 1)) →
        ∃ e : ℕ → ℝ, (∀ n : ℕ, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
            |q n γ| ≤ e n := by
      intro q hq
      choose N hN using fun k : ℕ => Filter.eventually_atTop.mp (hq k)
      let M : ℕ → ℕ := fun k => Finset.sup (Finset.range (k + 1)) (fun i => N i)
      have hNM : ∀ k : ℕ, N k ≤ M k := by
        intro k
        exact Finset.le_sup (f := fun i => N i)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      let S : ℕ → Finset ℕ := fun n =>
        (Finset.range (n + 1)).filter (fun j => M j ≤ n)
      let e : ℕ → ℝ := fun n =>
        if h : (S n).Nonempty then (1 : ℝ) / (((S n).max' h) + 1) else 1
      have hS_nonempty : ∀ᶠ n in atTop, (S n).Nonempty := by
        rw [Filter.eventually_atTop]
        refine ⟨M 0, ?_⟩
        intro n hn
        refine ⟨0, ?_⟩
        simp [S, hn]
      refine ⟨e, ?_, ?_, ?_⟩
      · intro n
        dsimp [e]
        split_ifs with h
        · positivity
        · norm_num
      · rw [tendsto_order]
        constructor
        · intro b hb
          filter_upwards with n
          have hnonneg : 0 ≤ e n := by
            dsimp [e]
            split_ifs with h
            · positivity
            · norm_num
          linarith
        · intro b hb
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
          rw [Filter.eventually_atTop]
          refine ⟨max (M k) k, ?_⟩
          intro n hn
          have hMk : M k ≤ n := le_trans (le_max_left _ _) hn
          have hkn : k ≤ n := le_trans (le_max_right _ _) hn
          have hmem : k ∈ S n := by
            simp [S, hMk, hkn]
          have hne : (S n).Nonempty := ⟨k, hmem⟩
          have hmax : k ≤ (S n).max' hne := Finset.le_max' (S n) k hmem
          have hle : (1 : ℝ) / (((S n).max' hne) + 1) ≤ (1 : ℝ) / (k + 1) := by
            apply one_div_le_one_div_of_le
            · positivity
            · exact_mod_cast Nat.succ_le_succ hmax
          have hee : e n = (1 : ℝ) / (((S n).max' hne) + 1) := by
            dsimp [e]
            simp [hne]
          rw [hee]
          linarith
      · filter_upwards [hS_nonempty] with n hne γ hγ
        let j := (S n).max' hne
        have hjmem : j ∈ S n := Finset.max'_mem (S n) hne
        have hjM : M j ≤ n := (Finset.mem_filter.mp hjmem).2
        have hNle : N j ≤ n := le_trans (hNM j) hjM
        have hqj := hN j n hNle γ hγ
        have hee : e n = (1 : ℝ) / (j + 1) := by
          dsimp [e, j]
          simp [hne]
        rw [hee]
        exact le_of_lt hqj
    obtain ⟨e1, he1_nonneg, he1_tend, he1_bound⟩ := extract
      (fun n γ => Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) * eta5 n) (by
        intro k
        have hpos : (0 : ℝ) < (1 : ℝ) / (k + 1) := by positivity
        simpa using hRate1 ((1 : ℝ) / (k + 1)) hpos)
    obtain ⟨e2, he2_nonneg, he2_tend, he2_bound⟩ := extract
      (fun n γ => eta2 n * ‖(info n γ).tg‖) (by
        intro k
        have hpos : (0 : ℝ) < (1 : ℝ) / (k + 1) := by positivity
        simpa using hRate2 ((1 : ℝ) / (k + 1)) hpos)
    let e : ℕ → ℝ := fun n =>
      C5 * |eta5 n| + C2 * (e2 n + C5 * (|eta2 n| * |eta5 n|)) + C5 * e1 n
    have he_nonneg : ∀ n, 0 ≤ e n := by
      intro n
      have h2 : 0 ≤ |eta2 n| * |eta5 n| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hC2' : 0 ≤ C2 := le_of_lt hC2
      have hC5' : 0 ≤ C5 := le_of_lt hC5
      have h_abs5 : 0 ≤ |eta5 n| := abs_nonneg _
      have hE2 := he2_nonneg n
      have hE1 := he1_nonneg n
      dsimp [e]
      positivity
    have heta2_abs : Tendsto (fun n : ℕ => |eta2 n|) atTop (𝓝 0) := by
      simpa using hRates.2.1.abs
    have heta5_abs : Tendsto (fun n : ℕ => |eta5 n|) atTop (𝓝 0) := by
      simpa using hRates.2.2.2.2.abs
    have hprod : Tendsto (fun n : ℕ => |eta2 n| * |eta5 n|) atTop (𝓝 0) := by
      simpa using heta2_abs.mul heta5_abs
    have he_tend : Tendsto e atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => C5 * |eta5 n|) atTop (𝓝 0) := by
        simpa using heta5_abs.const_mul C5
      have h2 : Tendsto (fun n : ℕ => C2 * (e2 n + C5 * (|eta2 n| * |eta5 n|))) atTop (𝓝 0) := by
        have hs : Tendsto (fun n : ℕ => e2 n + C5 * (|eta2 n| * |eta5 n|)) atTop (𝓝 0) := by
          simpa using he2_tend.add (hprod.const_mul C5)
        simpa using hs.const_mul C2
      have h3 : Tendsto (fun n : ℕ => C5 * e1 n) atTop (𝓝 0) := by
        simpa using he1_tend.const_mul C5
      have h12 : Tendsto
          (fun n : ℕ => C5 * |eta5 n| + C2 * (e2 n + C5 * (|eta2 n| * |eta5 n|)) + C5 * e1 n)
          atTop (𝓝 0) := by
        simpa using (h1.add h2).add h3
      simpa [e] using h12
    refine ⟨e, he_nonneg, he_tend, ?_⟩
    filter_upwards [he1_bound, he2_bound] with n he1n he2n γ hγ ω hF2 hF5
    let I : InfoMatrix (p n) := info n γ
    let w : Fin (p n) → ℝ := hatW n ω
    let ws : Fin (p n) → ℝ := wStar I
    let a : ℝ := dThetaTheta (ell n ω) (hatTheta n ω) (hatGamma n ω)
    let b : Fin (p n) → ℝ := fun j => dGammaTheta (ell n ω) (hatTheta n ω) (hatGamma n ω) j
    let tg : Fin (p n) → ℝ := I.tg
    have hF2' : Statlib.HighDim.Vocabulary.l1Norm (w - ws) ≤ C2 * eta2 n := by
      simpa [evF2, I, w, ws] using hF2
    have hF5' : hessianMaxDiff (ell n ω) (hatTheta n ω) (hatGamma n ω) I ≤ C5 * eta5 n := by
      simpa [I] using hF5
    have hH := hF5'
    simp only [hessianMaxDiff, max_le_iff] at hH
    have hAraw : |a - I.tt| ≤ C5 * eta5 n := hH.1.1
    have hCraw : ‖b - tg‖ ≤ C5 * eta5 n := by
      simpa [b, tg] using hH.2.1
    have hAabs : |a - I.tt| ≤ C5 * |eta5 n| := by
      calc |a - I.tt| ≤ C5 * eta5 n := hAraw
        _ ≤ |C5 * eta5 n| := le_abs_self _
        _ = C5 * |eta5 n| := by rw [abs_mul, abs_of_pos hC5]
    have hCabs : ‖b - tg‖ ≤ C5 * |eta5 n| := by
      calc ‖b - tg‖ ≤ C5 * eta5 n := hCraw
        _ ≤ |C5 * eta5 n| := le_abs_self _
        _ = C5 * |eta5 n| := by rw [abs_mul, abs_of_pos hC5]
    have hWabs : Statlib.HighDim.Vocabulary.l1Norm (w - ws) ≤ C2 * |eta2 n| := by
      calc Statlib.HighDim.Vocabulary.l1Norm (w - ws) ≤ C2 * eta2 n := hF2'
        _ ≤ |C2 * eta2 n| := le_abs_self _
        _ = C2 * |eta2 n| := by rw [abs_mul, abs_of_pos hC2]
    have hb_tg_coord : ∀ j : Fin (p n), |(b - tg) j| ≤ C5 * |eta5 n| := by
      intro j
      exact le_trans (by simpa using norm_le_pi_norm (b - tg) j) hCabs
    have hb_norm : ‖b‖ ≤ ‖tg‖ + C5 * |eta5 n| := by
      have hdecomp_b : b = (b - tg) + tg := by ext j; simp
      calc ‖b‖ = ‖(b - tg) + tg‖ := congrArg norm hdecomp_b
        _ ≤ ‖b - tg‖ + ‖tg‖ := norm_add_le _ _
        _ ≤ C5 * |eta5 n| + ‖tg‖ := by linarith [hCabs]
        _ = ‖tg‖ + C5 * |eta5 n| := by ring
    have hS2 : |∑ j : Fin (p n), (w j - ws j) * b j| ≤
        C2 * e2 n + C2 * C5 * (|eta2 n| * |eta5 n|) := by
      have hbase : |∑ j : Fin (p n), (w j - ws j) * b j| ≤
          Statlib.HighDim.Vocabulary.l1Norm (w - ws) * ‖b‖ := by
        have h := Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
          (w - ws) b ‖b‖ (norm_nonneg b) (by
            intro j; simpa using norm_le_pi_norm b j)
        simpa [Pi.sub_apply] using h
      calc |∑ j : Fin (p n), (w j - ws j) * b j|
          ≤ Statlib.HighDim.Vocabulary.l1Norm (w - ws) * ‖b‖ := hbase
        _ ≤ (C2 * |eta2 n|) * (‖tg‖ + C5 * |eta5 n|) :=
          mul_le_mul hWabs hb_norm (norm_nonneg b)
            (mul_nonneg (le_of_lt hC2) (abs_nonneg _))
        _ = C2 * (|eta2 n| * ‖tg‖) + C2 * C5 * (|eta2 n| * |eta5 n|) := by ring
        _ ≤ C2 * e2 n + C2 * C5 * (|eta2 n| * |eta5 n|) := by
          gcongr
          have hnormeq : |eta2 n| * ‖tg‖ = |eta2 n * ‖tg‖| := by
            rw [abs_mul, abs_of_nonneg (norm_nonneg tg)]
          rw [hnormeq]
          simpa [tg, I] using he2n γ hγ
    have hS3 : |∑ j : Fin (p n), ws j * (b j - tg j)| ≤ C5 * e1 n := by
      have hbase : |∑ j : Fin (p n), ws j * (b j - tg j)| ≤
          Statlib.HighDim.Vocabulary.l1Norm ws * (C5 * |eta5 n|) := by
        have h := Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
          ws (b - tg) (C5 * |eta5 n|) (by positivity) hb_tg_coord
        simpa [Pi.sub_apply] using h
      calc |∑ j : Fin (p n), ws j * (b j - tg j)|
          ≤ Statlib.HighDim.Vocabulary.l1Norm ws * (C5 * |eta5 n|) := hbase
        _ = C5 * (Statlib.HighDim.Vocabulary.l1Norm ws * |eta5 n|) := by ring
        _ = C5 * |Statlib.HighDim.Vocabulary.l1Norm ws * eta5 n| := by
          rw [abs_mul, abs_of_nonneg (Statlib.HighDim.Geometry.l1Norm_nonneg ws)]
        _ ≤ C5 * e1 n := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC5)
          simpa [ws, I] using he1n γ hγ
    have hdecomp : hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
          - Ipartial (info n γ)
        = (a - I.tt) - (∑ j : Fin (p n), (w j - ws j) * b j)
          - ∑ j : Fin (p n), ws j * (b j - tg j) := by
      have hsum1 : (∑ j : Fin (p n), (w j - ws j) * b j)
          = (∑ j : Fin (p n), w j * b j) - ∑ j : Fin (p n), ws j * b j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hsum2 : (∑ j : Fin (p n), ws j * (b j - tg j))
          = (∑ j : Fin (p n), ws j * b j) - ∑ j : Fin (p n), ws j * tg j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [hatI, Ipartial, I, w, ws, a, b, tg, hsum1, hsum2]
      ring
    have htri : |hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
          - Ipartial (info n γ)|
        ≤ |a - I.tt| + |∑ j : Fin (p n), (w j - ws j) * b j|
          + |∑ j : Fin (p n), ws j * (b j - tg j)| := by
      rw [hdecomp]
      have h1 : |(a - I.tt) - (∑ j : Fin (p n), (w j - ws j) * b j)
            - (∑ j : Fin (p n), ws j * (b j - tg j))|
          ≤ |(a - I.tt) - (∑ j : Fin (p n), (w j - ws j) * b j)|
            + |∑ j : Fin (p n), ws j * (b j - tg j)| := abs_sub _ _
      have h2 : |(a - I.tt) - (∑ j : Fin (p n), (w j - ws j) * b j)|
          ≤ |a - I.tt| + |∑ j : Fin (p n), (w j - ws j) * b j| := abs_sub _ _
      linarith
    calc |hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
          - Ipartial (info n γ)|
        ≤ |a - I.tt| + |∑ j : Fin (p n), (w j - ws j) * b j|
          + |∑ j : Fin (p n), ws j * (b j - tg j)| := htri
      _ ≤ C5 * |eta5 n| + (C2 * e2 n + C2 * C5 * (|eta2 n| * |eta5 n|)) + C5 * e1 n := by
        linarith [hAabs, hS2, hS3]
      _ = e n := by dsimp [e]; ring
  rcases hIbound with ⟨C', hC', hIlower⟩
  have hF2h := hU2
  have hF5h := hU5
  have hMeasS : ∀ (n : ℕ) (γ : Fin (p n) → ℝ), γ ∈ Theta0 p s n →
      MeasurableSet {ω : Ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γ)} ∧
      MeasurableSet {ω : Ω | evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)} ∧
      MeasurableSet (({ω : Ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γ)}) ∩
        {ω : Ω | evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)}) ∧
      MeasurableSet {ω : Ω | ¬ evF2 (C2 * eta2 n) (hatW n ω) (info n γ)} ∧
      MeasurableSet {ω : Ω | ¬ evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)} := by
    intro n γ hγ
    have hM12 := hMeas.2.2.2.2.2.2.2.2.2.2.2.1 n γ (C2 * eta2 n) hγ
    have hF2m : MeasurableSet {ω : Ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γ)} := hM12.2.1
    have hM12' := hMeas.2.2.2.2.2.2.2.2.2.2.2.1 n γ (C5 * eta5 n) hγ
    have hF5m : MeasurableSet
        {ω : Ω | evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ)} :=
      hM12'.2.2.2.2
    exact ⟨hF2m, hF5m, hF2m.inter hF5m, hF2m.compl, hF5m.compl⟩
  let q : ℕ → ℝ := fun n =>
    (Cpaper / Real.sqrt C') *
      |Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n)|
  have hq_nonneg : ∀ n, 0 ≤ q n := by
    intro n
    have h1 : 0 ≤ Cpaper := le_of_lt hCpaper
    have h2 : 0 < Real.sqrt C' := Real.sqrt_pos.mpr hC'
    positivity
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    have hrate_abs : Tendsto
        (fun n : ℕ => |Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n)|)
        atTop (𝓝 0) := by
      simpa using hRate3.abs
    have := hrate_abs.const_mul (Cpaper / Real.sqrt C')
    simpa [q] using this
  have hS0meas : ∀ n : ℕ, Measurable (fun ω : Ω =>
      hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)) := by
    intro n
    exact hMeas.2.2.2.2.1 n
  have hLin_meas : ∀ (n : ℕ) (γ : Fin (p n) → ℝ), γ ∈ Theta0 p s n →
      Measurable (fun ω : Ω => linearScore (ell n ω) γ (info n γ)) := by
    intro n γ hγ
    unfold linearScore
    refine (hMeas.2.2.2.2.2.1 n γ hγ).sub ?_
    classical
    have hsum : Measurable (fun ω : Ω =>
        ∑ j : Fin (p n), wStar (info n γ) j * dGamma (ell n ω) 0 γ j) := by
      induction (Finset.univ : Finset (Fin (p n))) using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact measurable_const
      | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (measurable_const.mul (hMeas.2.2.2.2.2.2.1 n γ hγ j)).add ih
    exact hsum
  let E : (n : ℕ) → (Fin (p n) → ℝ) → Set Ω := fun n γ =>
    {ω : Ω | |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
        - linearScore (ell n ω) γ (info n γ)|
      ≤ Cpaper * (eta2 n * eta3 n + eta1 n * eta4 n)}
  have hEmeas : ∀ (n : ℕ) (γ : Fin (p n) → ℝ), γ ∈ Theta0 p s n →
      MeasurableSet (E n γ) := by
    intro n γ hγ
    have hdiff : Measurable (fun ω : Ω =>
        |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          - linearScore (ell n ω) γ (info n γ)|) :=
      (hS0meas n).sub (hLin_meas n γ hγ) |>.abs
    have hset : E n γ = (fun ω : Ω =>
        |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          - linearScore (ell n ω) γ (info n γ)|) ⁻¹'
        Set.Iic (Cpaper * (eta2 n * eta3 n + eta1 n * eta4 n)) := rfl
    rw [hset]
    exact hdiff measurableSet_Iic
  have hUZ_bound : ∀ (n : ℕ) (γ : Fin (p n) → ℝ), γ ∈ Theta0 p s n → ∀ ω : Ω,
      ω ∈ E n γ →
      |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          / Real.sqrt (Ipartial (info n γ))
        - centralizedScore n (ell n ω) γ (info n γ)| ≤ q n := by
    intro n γ hγ ω hE
    have hIpos : 0 < Ipartial (info n γ) := lt_of_lt_of_le hC' (hIlower n γ hγ)
    have hsqrtIpos : 0 < Real.sqrt (Ipartial (info n γ)) := Real.sqrt_pos.mpr hIpos
    have hsqrtCpos : 0 < Real.sqrt C' := Real.sqrt_pos.mpr hC'
    have hsqn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hE' : |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
        - linearScore (ell n ω) γ (info n γ)|
        ≤ Cpaper * (eta2 n * eta3 n + eta1 n * eta4 n) := hE
    have hsum_nonneg : 0 ≤ eta2 n * eta3 n + eta1 n * eta4 n := by
      have hcnonneg : 0 ≤ Cpaper * (eta2 n * eta3 n + eta1 n * eta4 n) :=
        le_trans (abs_nonneg _) hE'
      by_contra hneg
      push_neg at hneg
      have : Cpaper * (eta2 n * eta3 n + eta1 n * eta4 n) < 0 :=
        mul_neg_of_pos_of_neg hCpaper hneg
      linarith
    have hEabs : |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
        - linearScore (ell n ω) γ (info n γ)|
        ≤ Cpaper * |eta2 n * eta3 n + eta1 n * eta4 n| := by
      simpa [abs_of_nonneg hsum_nonneg] using hE'
    have hdiff_eq : Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          / Real.sqrt (Ipartial (info n γ))
        - centralizedScore n (ell n ω) γ (info n γ)
        = Real.sqrt (n : ℝ) * (hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            - linearScore (ell n ω) γ (info n γ))
          / Real.sqrt (Ipartial (info n γ)) := by
      unfold centralizedScore
      ring
    have hnum : |Real.sqrt (n : ℝ) * (hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          - linearScore (ell n ω) γ (info n γ))|
        = Real.sqrt (n : ℝ) * |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            - linearScore (ell n ω) γ (info n γ)| := by
      rw [abs_mul, abs_of_nonneg hsqn]
    rw [hdiff_eq, abs_div, hnum, abs_of_pos hsqrtIpos]
    have hnum_le : Real.sqrt (n : ℝ) * |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          - linearScore (ell n ω) γ (info n γ)|
        ≤ Real.sqrt (n : ℝ) * (Cpaper * |eta2 n * eta3 n + eta1 n * eta4 n|) :=
      mul_le_mul_of_nonneg_left hEabs hsqn
    have hden : Real.sqrt C' ≤ Real.sqrt (Ipartial (info n γ)) :=
      Real.sqrt_le_sqrt (hIlower n γ hγ)
    calc Real.sqrt (n : ℝ) * |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            - linearScore (ell n ω) γ (info n γ)|
          / Real.sqrt (Ipartial (info n γ))
        ≤ Real.sqrt (n : ℝ) * (Cpaper * |eta2 n * eta3 n + eta1 n * eta4 n|)
          / Real.sqrt (Ipartial (info n γ)) := by
          exact div_le_div_of_nonneg_right hnum_le (le_of_lt hsqrtIpos)
      _ ≤ Real.sqrt (n : ℝ) * (Cpaper * |eta2 n * eta3 n + eta1 n * eta4 n|)
          / Real.sqrt C' := by
          gcongr
      _ = q n := by
          dsimp [q]
          rw [abs_mul, abs_of_nonneg hsqn]
          ring
  let μG : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hGaussCDF_eq : ∀ t : ℝ, gaussCDF t = (μG (Set.Iic t)).toReal := by
    intro t
    unfold gaussCDF Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF
    rfl
  have hGaussCDF_real : ∀ t : ℝ, gaussCDF t = μG.real (Set.Iic t) := by
    intro t
    rw [hGaussCDF_eq, Measure.real]
  have hGaussCDF_nonneg : ∀ t : ℝ, 0 ≤ gaussCDF t := by
    intro t
    rw [hGaussCDF_eq]
    positivity
  have hGaussCDF_le_one : ∀ t : ℝ, gaussCDF t ≤ 1 := by
    intro t
    rw [hGaussCDF_real]
    have hmono : μG.real (Set.Iic t) ≤ μG.real Set.univ :=
      MeasureTheory.measureReal_mono (μ := μG) (Set.subset_univ _)
    have huniv : μG.real Set.univ = 1 := by
      rw [Measure.real, measure_univ]
      simp
    linarith
  have hGaussCDF_mono : ∀ {a b : ℝ}, a ≤ b → gaussCDF a ≤ gaussCDF b := by
    intro a b hab
    rw [hGaussCDF_real, hGaussCDF_real]
    exact MeasureTheory.measureReal_mono (μ := μG) (Set.Iic_subset_Iic.mpr hab)
  have hGaussCDF_top : Tendsto gaussCDF atTop (𝓝 1) := by
    have hIic : Tendsto (fun t : ℝ => μG (Set.Iic t)) atTop (𝓝 (μG Set.univ)) :=
      MeasureTheory.tendsto_measure_Iic_atTop μG
    have hne : μG Set.univ ≠ ⊤ := by simp [μG]
    have hcomp := (ENNReal.tendsto_toReal hne).comp hIic
    have hcomp' : Tendsto (fun t : ℝ => (μG (Set.Iic t)).toReal) atTop
        (𝓝 ((μG Set.univ).toReal)) := by
      simpa [Function.comp] using hcomp
    have hfun : (fun t : ℝ => (μG (Set.Iic t)).toReal) = gaussCDF := by
      funext t
      exact (hGaussCDF_eq t).symm
    have hlim : (μG Set.univ).toReal = 1 := by
      have huniv : μG Set.univ = 1 := by simp [μG]
      rw [huniv]
      simp
    rw [hfun, hlim] at hcomp'
    exact hcomp'
  have hGaussTail : Tendsto
      (fun s : ℝ => gaussCDF (-s + 1) + (1 - gaussCDF (s - 1))) atTop (𝓝 0) := by
    have hmap_neg : Measure.map (fun x : ℝ => -x) μG = μG := by
      have h := ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
      simpa [μG] using h
    have hCDF_shift2 : Tendsto (fun s : ℝ => gaussCDF (s - 2)) atTop (𝓝 1) := by
      have hs : Tendsto (fun s : ℝ => s - 2) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        rw [Filter.eventually_atTop]
        refine ⟨B + 2, ?_⟩
        intro s hs
        linarith
      exact hGaussCDF_top.comp hs
    have hUpper_tend : Tendsto (fun s : ℝ => 1 - gaussCDF (s - 2)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hCDF_shift2
      simpa using this
    have hpoint : ∀ s : ℝ, gaussCDF (-s + 1) ≤ 1 - gaussCDF (s - 2) := by
      intro s
      have hpre_enn : μG (Set.Iic (-s + 1)) = μG (Set.Ici (s - 1)) := by
        have hmapapply := congrArg (fun ν : Measure ℝ => ν (Set.Ici (s - 1))) hmap_neg
        dsimp only at hmapapply
        rw [Measure.map_apply (continuous_neg.measurable) measurableSet_Ici] at hmapapply
        have hset : (fun x : ℝ => -x) ⁻¹' Set.Ici (s - 1) = Set.Iic (-s + 1) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
          constructor <;> intro h <;> linarith
        rw [hset] at hmapapply
        exact hmapapply
      have hrealpre : μG.real (Set.Iic (-s + 1)) = μG.real (Set.Ici (s - 1)) := by
        rw [Measure.real, Measure.real, hpre_enn]
      have hIci : μG.real (Set.Ici (s - 1)) = 1 - μG.real (Set.Iio (s - 1)) := by
        have hc := MeasureTheory.measureReal_compl (μ := μG) (s := Set.Iio (s - 1)) measurableSet_Iio
        have hset : (Set.Iio (s - 1))ᶜ = Set.Ici (s - 1) := by
          ext x; simp [Set.Ici, Set.Iio]
        have huniv : μG.real Set.univ = 1 := by
          rw [Measure.real, measure_univ]
          simp
        rw [hset, huniv] at hc
        exact hc
      have hsub : Set.Iic (s - 2) ⊆ Set.Iio (s - 1) := by
        intro x hx
        simp only [Set.mem_Iic, Set.mem_Iio] at hx ⊢
        linarith
      have hmono := MeasureTheory.measureReal_mono (μ := μG) hsub
      rw [hGaussCDF_real, hGaussCDF_real, hrealpre, hIci]
      linarith [hmono]
    have hle : ∀ s : ℝ,
        gaussCDF (-s + 1) + (1 - gaussCDF (s - 1))
          ≤ 2 * (1 - gaussCDF (s - 2)) := by
      intro s
      have hmono1 : gaussCDF (s - 2) ≤ gaussCDF (s - 1) :=
        hGaussCDF_mono (by linarith)
      have hpt := hpoint s
      linarith
    rw [tendsto_order]
    constructor
    · intro b hb
      filter_upwards with s
      have hnonneg1 := hGaussCDF_nonneg (-s + 1)
      have hle1 := hGaussCDF_le_one (s - 1)
      linarith
    · intro b hb
      have hb2 : 0 < b / 2 := by positivity
      have hev := (tendsto_order.mp hUpper_tend).2 (b / 2) hb2
      filter_upwards [hev] with s hs
      have hle_s := hle s
      linarith
  let M : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hpdf_bound : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x ≤ M := by
    intro x
    have hk := Statlib.StatFoundation.RandomVariable.Gaussian.gaussian_kernel_eq_gaussianPDFReal
      (σ := (1 : ℝ)) (by norm_num) (u := (0 : ℝ)) (z := x)
    have hk' : 1 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(0 - x) ^ 2 / (2 * (1 : ℝ) ^ 2)) = ProbabilityTheory.gaussianPDFReal 0 1 x := by
      simpa using hk
    rw [← hk']
    have hexp : Real.exp (-(0 - x) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 := by
      have hsq : 0 ≤ (0 - x) ^ 2 := sq_nonneg _
      have hden : (0 : ℝ) < 2 * (1 : ℝ) ^ 2 := by norm_num
      have hnonpos : -(0 - x) ^ 2 / (2 * (1 : ℝ) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq) (le_of_lt hden)
      have h := Real.exp_le_exp.mpr hnonpos
      simpa using h
    calc 1 / Real.sqrt (2 * Real.pi) * Real.exp (-(0 - x) ^ 2 / (2 * (1 : ℝ) ^ 2))
        ≤ 1 / Real.sqrt (2 * Real.pi) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = M := by dsimp [M]; ring
  have hIoc_bound : ∀ {u v : ℝ}, u ≤ v → μG.real (Set.Ioc u v) ≤ M * (v - u) := by
    intro u v huv
    have hμapply := ProbabilityTheory.gaussianReal_apply_eq_integral
      (0 : ℝ) (v := (1 : NNReal)) (by norm_num) (Set.Ioc u v)
    have hnonneg : 0 ≤ ∫ x in Set.Ioc u v, ProbabilityTheory.gaussianPDFReal 0 1 x := by
      apply MeasureTheory.integral_nonneg
      intro x
      exact ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
    have hreal_eq : μG.real (Set.Ioc u v) =
        ∫ x in Set.Ioc u v, ProbabilityTheory.gaussianPDFReal 0 1 x := by
      have h := congrArg ENNReal.toReal hμapply
      rw [ENNReal.toReal_ofReal hnonneg] at h
      simpa [Measure.real, μG] using h
    rw [hreal_eq]
    have hfin : (MeasureTheory.volume : Measure ℝ) (Set.Ioc u v) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hint_bound := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := (MeasureTheory.volume : Measure ℝ)) (s := Set.Ioc u v)
      (f := fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x) (C := M) hfin (by
        intro x hx
        rw [Real.norm_eq_abs,
          abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
        exact hpdf_bound x)
    have hvolreal : (MeasureTheory.volume : Measure ℝ).real (Set.Ioc u v) = v - u := by
      rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    have hnorm : |∫ x in Set.Ioc u v, ProbabilityTheory.gaussianPDFReal 0 1 x| ≤ M * (v - u) := by
      have hb := hint_bound
      rw [hvolreal] at hb
      simpa [Real.norm_eq_abs] using hb
    rw [abs_of_nonneg hnonneg] at hnorm
    exact hnorm
  have hGaussLip : ∀ a b : ℝ, |gaussCDF b - gaussCDF a| ≤ M * |b - a| := by
    intro a b
    rcases le_total a b with hab | hab
    · have hdiff : gaussCDF b - gaussCDF a = μG.real (Set.Ioc a b) := by
        rw [hGaussCDF_real b, hGaussCDF_real a]
        have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab
        have hmeas := MeasureTheory.measureReal_diff (μ := μG) hsub measurableSet_Iic
        have hset : Set.Iic b \ Set.Iic a = Set.Ioc a b := by
          ext x
          simp only [Set.mem_diff, Set.mem_Iic, Set.mem_Ioc]
          constructor
          · intro h; exact ⟨not_le.mp h.2, h.1⟩
          · intro h; exact ⟨h.2, not_le.mpr h.1⟩
        rw [hset] at hmeas
        linarith [hmeas]
      rw [hdiff]
      have hnonneg : 0 ≤ μG.real (Set.Ioc a b) := by
        have h0 : μG.real (∅ : Set ℝ) ≤ μG.real (Set.Ioc a b) :=
          MeasureTheory.measureReal_mono (μ := μG) (Set.empty_subset _)
        simpa using h0
      rw [abs_of_nonneg hnonneg]
      have hb := hIoc_bound hab
      have hba : |b - a| = b - a := abs_of_nonneg (by linarith)
      rw [hba]
      exact hb
    · have hdiff : gaussCDF a - gaussCDF b = μG.real (Set.Ioc b a) := by
        rw [hGaussCDF_real a, hGaussCDF_real b]
        have hsub : Set.Iic b ⊆ Set.Iic a := Set.Iic_subset_Iic.mpr hab
        have hmeas := MeasureTheory.measureReal_diff (μ := μG) hsub measurableSet_Iic
        have hset : Set.Iic a \ Set.Iic b = Set.Ioc b a := by
          ext x
          simp only [Set.mem_diff, Set.mem_Iic, Set.mem_Ioc]
          constructor
          · intro h; exact ⟨not_le.mp h.2, h.1⟩
          · intro h; exact ⟨h.2, not_le.mpr h.1⟩
        rw [hset] at hmeas
        linarith [hmeas]
      have hb := hIoc_bound hab
      have hswap : gaussCDF b - gaussCDF a = -(gaussCDF a - gaussCDF b) := by ring
      rw [hswap, abs_neg, hdiff]
      have hnonneg : 0 ≤ μG.real (Set.Ioc b a) := by
        have h0 : μG.real (∅ : Set ℝ) ≤ μG.real (Set.Ioc b a) :=
          MeasureTheory.measureReal_mono (μ := μG) (Set.empty_subset _)
        simpa using h0
      rw [abs_of_nonneg hnonneg]
      have hba : |b - a| = a - b := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [hba]
      exact hb
  have hTail : ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop atTop → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
        (μ n γ).real {ω : Ω | |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          / Real.sqrt (Ipartial (info n γ))| ≥ r n} < ε := by
    intro r hrpos hrtend ε hε
    let sseq : ℕ → ℝ := fun n => r n - q n
    have hs_tend : Tendsto sseq atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      have hq1 : ∀ᶠ n in atTop, q n < 1 :=
        (tendsto_order.mp hq_tend).2 1 zero_lt_one
      have hrB : ∀ᶠ n in atTop, B + 1 ≤ r n :=
        Filter.tendsto_atTop.mp hrtend (B + 1)
      filter_upwards [hq1, hrB] with n hq1n hrBn
      dsimp [sseq]
      linarith
    have hGaussEv : ∀ᶠ n in atTop,
        gaussCDF (-sseq n + 1) + (1 - gaussCDF (sseq n - 1)) < ε / 4 := by
      have hcomp := hGaussTail.comp hs_tend
      exact (tendsto_order.mp hcomp).2 (ε / 4) (by positivity)
    have hCLevent := hCLT (ε / 8) (by positivity)
    have hAcomp : ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
        (μ n γ).real (E n γ)ᶜ < ε / 2 := by
      have hA := hA1bound (ε / 2) (by positivity)
      filter_upwards [hA] with n hn γ hγ
      have hμE : 1 - ε / 2 < (μ n γ).real (E n γ) := by
        simpa [E, infoP] using hn γ hγ
      have hmeasE := hEmeas n γ hγ
      haveI : IsProbabilityMeasure (μ n γ) := hProb n γ
      have hcompl := MeasureTheory.measureReal_compl (μ := μ n γ) (s := E n γ) hmeasE
      have huniv : (μ n γ).real Set.univ = 1 := by
        rw [Measure.real, measure_univ]
        simp
      rw [hcompl, huniv]
      linarith
    filter_upwards [hAcomp, hCLevent, hGaussEv] with n hAn hCLTn hGn γ hγ
    have hZmeas : ∀ t : ℝ,
        MeasurableSet {ω : Ω | centralizedScore n (ell n ω) γ (info n γ) ≤ t} :=
      hMeas.2.2.2.2.2.2.2.2.2.2.2.2 n γ hγ
    have hZtail : (μ n γ).real
        {ω : Ω | |centralizedScore n (ell n ω) γ (info n γ)| ≥ sseq n} < ε / 2 := by
      let Z : Ω → ℝ := fun ω => centralizedScore n (ell n ω) γ (info n γ)
      have hsub1 : {ω : Ω | |Z ω| ≥ sseq n} ⊆
          {ω : Ω | Z ω ≤ -sseq n + 1} ∪ {ω : Ω | Z ω > sseq n - 1} := by
        intro ω hω
        have hω' : sseq n ≤ |Z ω| := hω
        rcases le_total 0 (Z ω) with hz | hz
        · right
          rw [abs_of_nonneg hz] at hω'
          change Z ω > sseq n - 1
          linarith [hω']
        · left
          rw [abs_of_nonpos hz] at hω'
          change Z ω ≤ -sseq n + 1
          linarith [hω']
      have hmono := MeasureTheory.measureReal_mono (μ := μ n γ) hsub1
      have hunion := MeasureTheory.measureReal_union_le (μ := μ n γ)
        {ω : Ω | Z ω ≤ -sseq n + 1} {ω : Ω | Z ω > sseq n - 1}
      have hclt1 := hCLTn γ hγ (-sseq n + 1)
      have hclt2 := hCLTn γ hγ (sseq n - 1)
      have hbound1 : (μ n γ).real {ω : Ω | Z ω ≤ -sseq n + 1}
          < gaussCDF (-sseq n + 1) + ε / 8 := by
        have := (abs_lt.mp hclt1).2
        linarith
      have hbound2 : (μ n γ).real {ω : Ω | Z ω > sseq n - 1}
          < 1 - gaussCDF (sseq n - 1) + ε / 8 := by
        have hZle_meas : MeasurableSet {ω : Ω | Z ω ≤ sseq n - 1} := hZmeas (sseq n - 1)
        have hset : {ω : Ω | Z ω > sseq n - 1} = ({ω : Ω | Z ω ≤ sseq n - 1})ᶜ := by
          ext ω
          simp [not_le]
        haveI : IsProbabilityMeasure (μ n γ) := hProb n γ
        have hcompl := MeasureTheory.measureReal_compl (μ := μ n γ)
          (s := {ω : Ω | Z ω ≤ sseq n - 1}) hZle_meas
        have huniv : (μ n γ).real Set.univ = 1 := by
          rw [Measure.real, measure_univ]
          simp
        have hgt_eq : (μ n γ).real {ω : Ω | Z ω > sseq n - 1}
            = 1 - (μ n γ).real {ω : Ω | Z ω ≤ sseq n - 1} := by
          rw [hset, hcompl, huniv]
        have hgt_gt := (abs_lt.mp hclt2).1
        linarith
      have hsum := le_trans hmono hunion
      have hfinal : (μ n γ).real {ω : Ω | |Z ω| ≥ sseq n}
          < gaussCDF (-sseq n + 1) + (1 - gaussCDF (sseq n - 1)) + ε / 4 := by
        linarith
      have hgn := hGn
      linarith
    have hUsub : {ω : Ω | |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          / Real.sqrt (Ipartial (info n γ))| ≥ r n}
        ⊆ (E n γ)ᶜ ∪ {ω : Ω | |centralizedScore n (ell n ω) γ (info n γ)| ≥ sseq n} := by
      intro ω hω
      by_contra hnot
      have hnot' : ω ∉ (E n γ)ᶜ ∪
          {ω : Ω | |centralizedScore n (ell n ω) γ (info n γ)| ≥ sseq n} := hnot
      have hEω : ω ∈ E n γ := by
        by_contra hc
        exact hnot' (Or.inl hc)
      have hZlt : |centralizedScore n (ell n ω) γ (info n γ)| < sseq n := by
        have hnotZ : ω ∉
            {ω : Ω | |centralizedScore n (ell n ω) γ (info n γ)| ≥ sseq n} :=
          fun hZ => hnot' (Or.inr hZ)
        exact not_le.mp hnotZ
      have hbound := hUZ_bound n γ hγ ω hEω
      have hU_lt : |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            / Real.sqrt (Ipartial (info n γ))| < sseq n + q n := by
        have haeq : Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              / Real.sqrt (Ipartial (info n γ))
            = centralizedScore n (ell n ω) γ (info n γ)
              + (Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
                  / Real.sqrt (Ipartial (info n γ))
                - centralizedScore n (ell n ω) γ (info n γ)) := by ring
        calc |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              / Real.sqrt (Ipartial (info n γ))|
            = |centralizedScore n (ell n ω) γ (info n γ)
                + (Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
                    / Real.sqrt (Ipartial (info n γ))
                  - centralizedScore n (ell n ω) γ (info n γ))| := congrArg abs haeq
          _ ≤ |centralizedScore n (ell n ω) γ (info n γ)|
                + |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
                    / Real.sqrt (Ipartial (info n γ))
                  - centralizedScore n (ell n ω) γ (info n γ)| := abs_add_le _ _
          _ ≤ |centralizedScore n (ell n ω) γ (info n γ)| + q n := by linarith [hbound]
          _ < sseq n + q n := by linarith [hZlt]
      have hrlt : r n ≤ |Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            / Real.sqrt (Ipartial (info n γ))| := hω
      have : r n < r n := by
        dsimp [sseq] at hU_lt
        linarith
      exact lt_irrefl (r n) this
    have hmono := MeasureTheory.measureReal_mono (μ := μ n γ) hUsub
    have hunion := MeasureTheory.measureReal_union_le (μ := μ n γ)
      (E n γ)ᶜ {ω : Ω | |centralizedScore n (ell n ω) γ (info n γ)| ≥ sseq n}
    have hAn' := hAn γ hγ
    linarith
  obtain ⟨δ, hδpos, hδtend, hδbound⟩ :=
    uniform_studentization_error_3d7dd930 p s μ ell hatTheta hatGamma hatW info
      eta2 eta5 C2 C5 hC2 hC5 hProb ⟨C', hC', hIlower⟩
      hRates.2.1 hRates.2.2.2.2 hRate1 hRate2 hU2 hU5 hMeasS hTail hPartial
  have hA2' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n → ∀ t : ℝ,
        |(μ n γ).real {ω : Ω |
            Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              / Real.sqrt (Ipartial (info n γ)) ≤ t} - gaussCDF t| < ε := by
    intro ε2 hε2
    filter_upwards [hA2 ε2 hε2] with n hn γ hγ t
    have hIpos : 0 < Ipartial (info n γ) := lt_of_lt_of_le hC' (hIlower n γ hγ)
    have hset : {ω : Ω |
        Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          / Real.sqrt (Ipartial (info n γ)) ≤ t}
        = {ω : Ω |
        Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          * invSqrt (Ipartial (info n γ)) ≤ t} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      have heq : Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            / Real.sqrt (Ipartial (info n γ))
          = Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            * invSqrt (Ipartial (info n γ)) := by
        rw [div_eq_mul_inv, invSqrt, if_pos hIpos]
      rw [heq]
    rw [hset]
    simpa [infoP] using hn γ hγ t
  have hMδε : ∀ᶠ n in atTop, M * δ n < ε / 3 := by
    have hmt : Tendsto (fun n : ℕ => M * δ n) atTop (𝓝 0) := by
      simpa using hδtend.const_mul M
    exact (tendsto_order.mp hmt).2 (ε / 3) (by positivity)
  have hδε := hδbound (ε / 3) (by positivity)
  have hA2ε := hA2' (ε / 3) (by positivity)
  filter_upwards [hδε, hA2ε, hMδε] with n hδn hA2n hMn γ hγ t
  let U : Ω → ℝ := fun ω =>
    Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
      / Real.sqrt (Ipartial (info n γ))
  let Ahat : Set Ω :=
    {ω : Ω | hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) ≤ t}
  let Err : Set Ω :=
    {ω : Ω | |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω| ≥ δ n}
  have herr : (μ n γ).real Err < ε / 3 := by
    simpa [Err, U] using hδn γ hγ
  have hUplus := hA2n γ hγ (t + δ n)
  have hUminus := hA2n γ hγ (t - δ n)
  have hUplus' : (μ n γ).real {ω : Ω | U ω ≤ t + δ n}
      < gaussCDF (t + δ n) + ε / 3 := by
    have h := (abs_lt.mp hUplus).2
    have hsetU : {ω : Ω | U ω ≤ t + δ n} =
        {ω : Ω | Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          / Real.sqrt (Ipartial (info n γ)) ≤ t + δ n} := rfl
    rw [hsetU]
    linarith
  have hUminus' : gaussCDF (t - δ n) - ε / 3
      < (μ n γ).real {ω : Ω | U ω ≤ t - δ n} := by
    have h := (abs_lt.mp hUminus).1
    have hsetU : {ω : Ω | U ω ≤ t - δ n} =
        {ω : Ω | Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
          / Real.sqrt (Ipartial (info n γ)) ≤ t - δ n} := rfl
    rw [hsetU]
    linarith
  have hδnonneg : 0 ≤ δ n := le_of_lt (hδpos n)
  have hinc1 : gaussCDF (t + δ n) - gaussCDF t ≤ M * δ n := by
    have h := hGaussLip t (t + δ n)
    have habs : |t + δ n - t| = δ n := by
      rw [show t + δ n - t = δ n by ring, abs_of_nonneg hδnonneg]
    rw [habs] at h
    exact le_trans (le_abs_self _) h
  have hinc2 : gaussCDF t - gaussCDF (t - δ n) ≤ M * δ n := by
    have h := hGaussLip (t - δ n) t
    have habs : |t - (t - δ n)| = δ n := by
      rw [show t - (t - δ n) = δ n by ring, abs_of_nonneg hδnonneg]
    rw [habs] at h
    exact le_trans (le_abs_self _) h
  have hsubU : Ahat ⊆ {ω : Ω | U ω ≤ t + δ n} ∪ Err := by
    intro ω hω
    by_cases herrω : ω ∈ Err
    · exact Or.inr herrω
    · left
      have hhatle : hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) ≤ t := hω
      have hnot : ¬ (|hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω|
          ≥ δ n) := herrω
      have hlt : |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω|
          < δ n := not_le.mp hnot
      have hdiff_le : U ω - hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
          ≤ |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have : U ω < t + δ n := by linarith
      exact le_of_lt this
  have hsubL : {ω : Ω | U ω ≤ t - δ n} ⊆ Ahat ∪ Err := by
    intro ω hω
    by_cases herrω : ω ∈ Err
    · exact Or.inr herrω
    · left
      have hhatle : U ω ≤ t - δ n := hω
      have hnot : ¬ (|hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω|
          ≥ δ n) := herrω
      have hlt : |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω|
          < δ n := not_le.mp hnot
      have hdiff_le : hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω
          ≤ |hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) - U ω| :=
        le_abs_self _
      have : hatU n (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω) ≤ t := by linarith
      exact this
  have hUpper_measure := le_trans
    (MeasureTheory.measureReal_mono (μ := μ n γ) hsubU)
    (MeasureTheory.measureReal_union_le (μ := μ n γ) {ω : Ω | U ω ≤ t + δ n} Err)
  have hUpper_lt : (μ n γ).real Ahat < gaussCDF (t + δ n) + 2 * (ε / 3) := by
    linarith [hUpper_measure, hUplus', herr]
  have hLower_measure := le_trans
    (MeasureTheory.measureReal_mono (μ := μ n γ) hsubL)
    (MeasureTheory.measureReal_union_le (μ := μ n γ) Ahat Err)
  have hLower_gt : gaussCDF (t - δ n) - 2 * (ε / 3) < (μ n γ).real Ahat := by
    linarith [hLower_measure, hUminus', herr]
  have hUpper_diff : (μ n γ).real Ahat - gaussCDF t < ε := by
    linarith [hUpper_lt, hinc1, hMn]
  have hLower_diff : gaussCDF t - (μ n γ).real Ahat < ε := by
    linarith [hLower_gt, hinc2, hMn]
  change |(μ n γ).real Ahat - gaussCDF t| < ε
  rw [abs_lt]
  constructor <;> linarith
  /- @proof-region region.root.f24ab6e06876 end -/

end Statlib.Imported

-- Paper root revision 7ec2f674-0cc9-43ba-a6f8-dbb457ab614f

