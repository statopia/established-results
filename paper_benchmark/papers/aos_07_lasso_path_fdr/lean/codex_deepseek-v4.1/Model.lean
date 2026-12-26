import StochasticModel

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

/-! ### Canonical Gaussian regression experiments -/

/-- All random inputs at sample size `(n, p)`: design entries, coefficients, and noise. -/
abbrev Sample (n p : ℕ) := (Fin n × Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ)

/-- Variance `1/n` of each design entry, as a nonnegative real. -/
def entryVar (n : ℕ) : ℝ≥0 :=
  if hn : n = 0 then 0 else
    ⟨1 / (n : ℝ), by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      positivity⟩

/-- Variance `σ²` of each noise coordinate. -/
def noiseVar (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

/-- The i.i.d. `N(0,1/n)` design law on `Fin n × Fin p`. -/
def designMeasure (n p : ℕ) : Measure (Fin n × Fin p → ℝ) :=
  Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 (entryVar n))

/-- The i.i.d. prior law on `Fin p`. -/
def priorMeasure (p : ℕ) (ν : Measure ℝ) : Measure (Fin p → ℝ) :=
  Measure.pi (fun _ : Fin p => ν)

/-- The i.i.d. `N(0,σ²)` noise law on `Fin n`. -/
def noiseMeasure (n : ℕ) (σ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 (noiseVar σ))

/-- The full product law for `(X, β, z)` with independent blocks. -/
def modelMeasure (n p : ℕ) (σ : ℝ) (ν : Measure ℝ) : Measure (Sample n p) :=
  (designMeasure n p).prod ((priorMeasure p ν).prod (noiseMeasure n σ))

/-- The design matrix as a function of the sample. -/
def Xof {n p : ℕ} (ω : Sample n p) : Mat n p := fun i j => ω.1 (i, j)

/-- The true coefficient vector as a function of the sample. -/
def betaOf {n p : ℕ} (ω : Sample n p) : Vec p := WithLp.toLp 2 ω.2.1

/-- The noise vector as a function of the sample. -/
def zOf {n p : ℕ} (ω : Sample n p) : Vec n := WithLp.toLp 2 ω.2.2

/-- The response vector `y = X β + z`. -/
def yOf {n p : ℕ} (ω : Sample n p) : Vec n :=
  matVec (Xof ω) (betaOf ω) + zOf ω

/-! ### The working hypothesis on the prior -/

/-- A prior law with total mass one, atom at zero of mass `1-ε`, and finite second moment. -/
def IsPriorLaw (ν : Measure ℝ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ν {x : ℝ | x ≠ 0} = ENNReal.ofReal ε ∧
    Integrable (fun x : ℝ => x ^ 2) ν

/-- A measurable Lasso estimator family on the canonical Gaussian model. -/
structure LassoFamily (n p : ℕ → ℕ) (σ : ℝ) (ν : Measure ℝ) where
  betaHat : ∀ k, Sample (n k) (p k) → ℝ → Vec (p k)
  measurable_betaHat : ∀ k (lam : ℝ),
    Measurable (fun ω : Sample (n k) (p k) => betaHat k ω lam)
  isMin_betaHat : ∀ k (ω : Sample (n k) (p k)) (lam : ℝ), 0 < lam →
    ∀ b : Vec (p k),
      lassoObj (Xof ω) (yOf ω) lam (betaHat k ω lam) ≤
        lassoObj (Xof ω) (yOf ω) lam b

/-! ### False and true discoveries -/

def Vof {n p : ℕ} (est : Sample n p → ℝ → Vec p) (ω : Sample n p) (lam : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin p => est ω lam j ≠ 0 ∧ betaOf ω j = 0)).card

def Tof {n p : ℕ} (est : Sample n p → ℝ → Vec p) (ω : Sample n p) (lam : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin p => est ω lam j ≠ 0 ∧ betaOf ω j ≠ 0)).card

def kOf {n p : ℕ} (ω : Sample n p) : ℕ := (support (betaOf ω)).card

/-- False discovery proportion `V / (V + T ∨ 1)`. -/
def FDPof {n p : ℕ} (est : Sample n p → ℝ → Vec p) (ω : Sample n p) (lam : ℝ) : ℝ :=
  (Vof est ω lam : ℝ) / max ((Vof est ω lam + Tof est ω lam : ℕ) : ℝ) 1

/-- True positive proportion `T / (k ∨ 1)`. -/
def TPPof {n p : ℕ} (est : Sample n p → ℝ → Vec p) (ω : Sample n p) (lam : ℝ) : ℝ :=
  (Tof est ω lam : ℝ) / max ((kOf ω : ℕ) : ℝ) 1

/-! ### Convergence in probability along a sequence of experiments -/

/-- A sequence of events has probability tending to one. -/
def TendstoProbOne {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (E : ∀ k, Set (Ω k)) : Prop :=
  Tendsto (fun k => (μ k (E k)).toReal) atTop (𝓝 1)

/-- A sequence of real random variables converges to a constant in probability. -/
def TendstoInProb {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (f : ∀ k, Ω k → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun k => (μ k {ω : Ω k | ε ≤ |f k ω - c|}).toReal)
    atTop (𝓝 0)

/-- Convergence in probability is unchanged under equality of the random variables. -/
lemma TendstoInProb.congr {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {f g : ∀ k, Ω k → ℝ} {c c' : ℝ}
    (hfg : ∀ k ω, f k ω = g k ω) (hcc : c = c')
    (h : TendstoInProb μ f c) : TendstoInProb μ g c' := by
  subst hcc
  intro ε hε
  have hEq : (fun k => (μ k {ω : Ω k | ε ≤ |g k ω - c|}).toReal) =
      (fun k => (μ k {ω : Ω k | ε ≤ |f k ω - c|}).toReal) := by
    funext k
    congr 2
    ext ω
    simp [hfg k ω]
  rw [hEq]
  exact h ε hε

lemma ENNReal.toReal_compl_eq_one_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    (μ sᶜ).toReal = 1 - (μ s).toReal := by
  rw [measure_compl hs (measure_ne_top μ s)]
  have hle : μ s ≤ 1 := by
    simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ s)
  rw [measure_univ, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]

lemma ENNReal.toReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : (μ s).toReal ≤ 1 := by
  have hle : μ s ≤ 1 := by
    simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ s)
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- A probability-one statement for a sequence of experiments is monotone in the events. -/
lemma TendstoProbOne.mono {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {A B : ∀ k, Set (Ω k)}
    (hAB : ∀ k, A k ⊆ B k)
    (hA : TendstoProbOne μ A) : TendstoProbOne μ B := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA
    (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · exact Eventually.of_forall fun k =>
      ENNReal.toReal_mono (measure_ne_top (μ k) _) (measure_mono (hAB k))
  · exact Eventually.of_forall fun k => ENNReal.toReal_le_one_of_prob (μ k) (B k)

/-- Intersection of two events whose probabilities tend to one also has probability tending to one. -/
lemma TendstoProbOne.inter {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {A B : ∀ k, Set (Ω k)}
    (hAmeas : ∀ k, MeasurableSet (A k)) (hBmeas : ∀ k, MeasurableSet (B k))
    (hA : TendstoProbOne μ A) (hB : TendstoProbOne μ B) :
    TendstoProbOne μ (fun k => A k ∩ B k) := by
  have hLow : Tendsto (fun k => (μ k (A k)).toReal + (μ k (B k)).toReal - 1)
      atTop (𝓝 1) := by
    have h := hA.add hB
    have h' : Tendsto (fun k => (μ k (A k)).toReal + (μ k (B k)).toReal - 1)
        atTop (𝓝 (1 + 1 - 1)) := h.sub tendsto_const_nhds
    norm_num at h'
    exact h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow
    (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    have hmeasAB : MeasurableSet (A k ∩ B k) := hAmeas k |>.inter (hBmeas k)
    have hcompl : μ k ((A k ∩ B k)ᶜ) ≤ μ k ((A k)ᶜ) + μ k ((B k)ᶜ) := by
      have hset : (A k ∩ B k)ᶜ = (A k)ᶜ ∪ (B k)ᶜ := by
        ext x
        by_cases hx : x ∈ A k <;> by_cases hy : x ∈ B k <;> simp [hx, hy]
      rw [hset]
      exact measure_union_le (μ := μ k) ((A k)ᶜ) ((B k)ᶜ)
    have hfin : μ k ((A k)ᶜ) + μ k ((B k)ᶜ) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have hleR := ENNReal.toReal_mono hfin hcompl
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hleR
    have hAeq := ENNReal.toReal_compl_eq_one_sub (μ k) (hAmeas k)
    have hBeq := ENNReal.toReal_compl_eq_one_sub (μ k) (hBmeas k)
    have hIeq := ENNReal.toReal_compl_eq_one_sub (μ k) hmeasAB
    rw [hAeq, hBeq] at hleR
    linarith
  · exact Eventually.of_forall fun k => ENNReal.toReal_le_one_of_prob (μ k) (A k ∩ B k)

/-- Finite intersections preserve probability tending to one. -/
lemma TendstoProbOne.inter_finset {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {ι : Type*} (s : Finset ι) (A : ι → ∀ k, Set (Ω k))
    (hmeas : ∀ i ∈ s, ∀ k, MeasurableSet (A i k))
    (hA : ∀ i ∈ s, TendstoProbOne μ (A i)) :
    TendstoProbOne μ (fun k => ⋂ i ∈ s, A i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      have hone : Tendsto (fun k => (μ k Set.univ).toReal) atTop (𝓝 1) := by
        have hEq : (fun k => (μ k Set.univ).toReal) = fun _ => (1 : ℝ) := by
          funext k
          simp
        rw [hEq]
        exact tendsto_const_nhds
      exact hone
  | insert a s ha ih =>
      have hmeas_a := hmeas a (Finset.mem_insert_self a s)
      have hmeas_s : ∀ i ∈ s, ∀ k, MeasurableSet (A i k) := by
        intro i hi
        exact hmeas i (Finset.mem_insert_of_mem hi)
      have hA_s : ∀ i ∈ s, TendstoProbOne μ (A i) := by
        intro i hi
        exact hA i (Finset.mem_insert_of_mem hi)
      have hI := ih hmeas_s hA_s
      have hImeas : ∀ k, MeasurableSet (⋂ i ∈ s, A i k) := by
        intro k
        exact MeasurableSet.biInter (s.finite_toSet.countable) (fun i hi => hmeas_s i hi k)
      have hInter := TendstoProbOne.inter hmeas_a hImeas (hA a (Finset.mem_insert_self a s)) hI
      convert hInter using 1
      · funext k
        ext ω
        simp [Finset.mem_insert, Set.mem_iInter]

end
end LassoFDR
