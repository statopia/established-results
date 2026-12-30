import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ProvedNodes.Node_569403535_223ec797_b8b9f339

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem categorical_count_map_clt_36ebd0c1 : ∀ {k p : ℕ} (hk : 1 ≤ k)
    (Theta : Set (Vec p)) (hopen : IsOpen Theta)
    (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure (Fin k))
    (hpi : ∀ j : Fin k, 0 < cellVector (P theta0) j)
    (hpiSum : (∑ j : Fin k, cellVector (P theta0) j) = 1)
    (B : Vec p →L[ℝ] Vec k)
    (hB : HasFDerivWithinAt (fun theta : Vec p => cellVector (P theta)) B Theta theta0)
    (H : Set (Vec p)) (hHnonempty : H.Nonempty) (hHcompact : IsCompact H)
    (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (htau : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop)
    (lam : ℝ≥0∞) (hlam : lam < ⊤)
    (hlambda : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * g n ^ 2)) atTop (𝓝 lam))
    (X : (n : ℕ) → (Fin n → Fin k) → CountSpace k)
    (hX : ∀ (n : ℕ) (y : Fin n → Fin k) (j : Fin k),
      (X n y).val j = g n *
        ((∑ i : Fin n, if y i = j then (1 : ℝ) else 0) - (n : ℝ) * cellVector (P theta0) j)),
    ∀ h : Vec p, h ∈ H →
      let nu : Measure (CountSpace k) := gaussianCount (cellVector (P theta0)) B lam.toReal h
      let s : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ)⁻¹ + (((n : ℝ) * g n) ^ 2)⁻¹)
      let sample : (n : ℕ) → Measure (Fin n → Fin k) := fun n =>
        Measure.pi (fun _ : Fin n => (P (theta0 + s n • h) : Measure (Fin k)))
      IsProbabilityMeasure nu ∧
        ∀ f : BoundedContinuousFunction (CountSpace k) ℝ,
          Tendsto (fun n : ℕ => ∫ a, f a ∂(Measure.map (X n) (sample n)))
            atTop (𝓝 (∫ a, f a ∂nu)) := by
  /- @proof-region region.target-node.session.28f77726fc96645c begin -/
  intro k p hk Theta hopen theta0 hzero P hpi hpiSum B hB H hHnonempty hHcompact
    g hg htau lam hlam hlambda X hX h hh nu s sample
  have hpos : ∀ᶠ n in atTop, 0 < g n := by
    filter_upwards [tendsto_atTop.1 htau (1 : ℝ)] with n hn
    by_contra! hn'
    have hle : (n : ℝ) * g n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn'
    linarith
  let gt : ℕ → ℝ := fun n => if 0 < g n then g n else 1
  have hgt : ∀ n : ℕ, 0 < n → 0 < gt n := by
    intro n _
    dsimp [gt]
    split <;> positivity
  have hgg : g =ᶠ[atTop] gt := by
    filter_upwards [hpos] with n hn
    simp [gt, hn]
  have hgt0 : Tendsto gt atTop (𝓝 0) := hg.congr' hgg
  have hgtt : Tendsto (fun n : ℕ => (n : ℝ) * gt n) atTop atTop := by
    apply htau.congr'
    filter_upwards [hgg] with n hn
    simp only [hn]
  have hgtl : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * gt n ^ 2))
      atTop (𝓝 lam) := by
    apply hlambda.congr'
    filter_upwards [hgg] with n hn
    simp only [hn]
  let pad (x : Vec p) : Fin (p + 1) → ℝ := Fin.cases 0 (fun j => x j)
  let Il : Vec p →ₗ[ℝ] Vec (p + 1) :=
    { toFun := fun x => WithLp.toLp 2 (pad x)
      map_add' := by
        intro x y
        apply (WithLp.linearEquiv 2 ℝ (Fin (p + 1) → ℝ)).injective
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · change pad (x + y) 0 = pad x 0 + pad y 0
          simp [pad]
        · change pad (x + y) i.succ = pad x i.succ + pad y i.succ
          simp only [pad, Fin.cases_succ]
          rfl
      map_smul' := by
        intro c x
        apply (WithLp.linearEquiv 2 ℝ (Fin (p + 1) → ℝ)).injective
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · change pad (c • x) 0 = c * pad x 0
          simp [pad]
        · change pad (c • x) i.succ = c * pad x i.succ
          simp only [pad, Fin.cases_succ]
          rfl }
  let Rl : Vec (p + 1) →ₗ[ℝ] Vec p :=
    { toFun := fun x => WithLp.toLp 2 (fun j => x j.succ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let I : Vec p →L[ℝ] Vec (p + 1) := Il.toContinuousLinearMap
  let R : Vec (p + 1) →L[ℝ] Vec p := Rl.toContinuousLinearMap
  have hRI (x : Vec p) : R (I x) = x := by
    apply (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).injective
    funext j
    change pad x j.succ = x j
    simp [pad]
  have hBat : HasFDerivAt (fun theta : Vec p => cellVector (P theta)) B theta0 :=
    hB.hasFDerivAt (hopen.mem_nhds hzero)
  let Theta' : Set (Vec (p + 1)) := R ⁻¹' Theta
  let H' : Set (Vec (p + 1)) := I '' H
  have hz' : I theta0 ∈ interior Theta' := by
    have ho' : IsOpen Theta' := hopen.preimage R.continuous
    rw [ho'.interior_eq]
    change R (I theta0) ∈ Theta
    rwa [hRI]
  have hB' : HasFDerivWithinAt (fun theta => cellVector (P (R theta))) (B.comp R)
      Theta' (I theta0) := by
    have hd : HasFDerivAt (fun theta : Vec p => cellVector (P theta)) B (R (I theta0)) := by
      rwa [hRI]
    exact (hd.comp (I theta0) R.hasFDerivAt).hasFDerivWithinAt
  have hclt := statopia_math_node_569403535_223ec797 hk (by omega : 1 ≤ p + 1)
    Theta' (I theta0) hz' (fun theta => P (R theta)) (by simpa only [hRI] using hpi)
    (B.comp R) hB' H' (hHnonempty.image I) (hHcompact.image I.continuous)
    gt hgt hgt0 hgtt lam hlam hgtl
  have hnorm (Q : ProbabilityMeasure (Fin k)) : ∑ j : Fin k, cellVector Q j = 1 := by
    change (∑ j ∈ (Finset.univ : Finset (Fin k)), (Q : Measure (Fin k)).real {j}) = 1
    rw [sum_measureReal_singleton]
    simpa using (measureReal_univ_eq_one (μ := (Q : Measure (Fin k))))
  let L : Vec k →L[ℝ] ℝ := ∑ j : Fin k, EuclideanSpace.proj j
  have hL (x : Vec k) : L x = ∑ j : Fin k, x j := by
    classical
    simp [L, EuclideanSpace.proj]
  have hsumB (v : Vec p) : ∑ j : Fin k, B v j = 0 := by
    have heq : (fun x : Vec p => L (cellVector (P x))) = fun _ => (1 : ℝ) := by
      funext x
      rw [hL, hnorm]
    have hd : HasFDerivAt (fun x : Vec p => L (cellVector (P x))) (L.comp B) theta0 :=
      L.hasFDerivAt.comp theta0 hBat
    rw [heq] at hd
    have h0 := hd.unique (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) theta0)
    have hv := congrArg (fun A : Vec p →L[ℝ] ℝ => A v) h0
    change L (B v) = 0 at hv
    simpa only [hL] using hv
  let incl : CountSpace k → (Fin k → ℝ) := Subtype.val
  have hclosed : IsClosed {u : Fin k → ℝ | ∑ j : Fin k, u j = 0} := by
    apply isClosed_eq _ continuous_const
    fun_prop
  have hEmb : MeasurableEmbedding incl := MeasurableEmbedding.subtype_coe hclosed.measurableSet
  have hgauss (v : Vec p) : IsProbabilityMeasure
      (gaussianCount (cellVector (P theta0)) B lam.toReal v) := by
    let A (u : Fin k → ℝ) (i : Fin k) : ℝ :=
      Real.sqrt (1 + lam.toReal) * B v i +
      Real.sqrt lam.toReal * (u i - cellVector (P theta0) i * ∑ j : Fin k, u j)
    have hA (u : Fin k → ℝ) : ∑ i : Fin k, A u i = 0 := by
      dsimp [A]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumB, mul_zero, zero_add,
        ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hpiSum, one_mul, sub_self,
        mul_zero]
    let Ac : (Fin k → ℝ) → CountSpace k := fun u => ⟨A u, hA u⟩
    have hmA : Measurable A := by
      apply Continuous.measurable
      dsimp [A]
      fun_prop
    have hmAc : Measurable Ac := hmA.subtype_mk
    let m : Measure (Fin k → ℝ) := Measure.pi
      (fun j : Fin k => gaussianReal 0 (Real.toNNReal (cellVector (P theta0) j)))
    change IsProbabilityMeasure (Measure.comap incl (Measure.map A m))
    have he : incl ∘ Ac = A := rfl
    rw [← he, ← Measure.map_map hEmb.measurable hmAc, hEmb.comap_map]
    constructor
    rw [Measure.map_apply hmAc MeasurableSet.univ]
    simp [m]
  refine ⟨hgauss h, ?_⟩
  let st (n : ℕ) : ℝ := Real.sqrt ((n : ℝ)⁻¹ + (((n : ℝ) * gt n) ^ 2)⁻¹)
  let Z (n : ℕ) (y : Fin n → Fin k) (j : Fin k) : ℝ :=
    gt n * ((∑ i : Fin n, if y i = j then (1 : ℝ) else 0) -
      (n : ℝ) * cellVector (P theta0) j)
  have hZ (n : ℕ) (y : Fin n → Fin k) : ∑ j, Z n y j = 0 := by
    have hcounts : (∑ j : Fin k, ∑ i : Fin n, if y i = j then (1 : ℝ) else 0) = n := by
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
    dsimp [Z]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcounts, ← Finset.mul_sum,
      hpiSum, mul_one, sub_self, mul_zero]
  let Zc (n : ℕ) (y : Fin n → Fin k) : CountSpace k := ⟨Z n y, hZ n y⟩
  let S (n : ℕ) (v : Vec p) : Measure (Fin n → Fin k) :=
    Measure.pi (fun _ : Fin n => (P (theta0 + st n • v) : Measure (Fin k)))
  let C (n : ℕ) (v : Vec p) : Measure (CountSpace k) := Measure.map (Zc n) (S n v)
  have hpull (n : ℕ) (W : (Fin n → Fin k) → CountSpace k)
      (m : Measure (Fin n → Fin k)) :
      Measure.comap incl (Measure.map (incl ∘ W) m) = Measure.map W m := by
    rw [← Measure.map_map hEmb.measurable Measurable.of_discrete, hEmb.comap_map]
  have hC (n : ℕ) (v : Vec p) : IsProbabilityMeasure (C n v) := by
    constructor
    change Measure.map (Zc n) (S n v) Set.univ = 1
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]
    simp [S]
  let C' (n : ℕ) (v : Vec (p + 1)) : Measure (CountSpace k) :=
    Measure.comap incl (Measure.map
      (fun y : Fin n → Fin k => fun j : Fin k => gt n *
        ((∑ i : Fin n, if y i = j then (1 : ℝ) else 0) -
          (n : ℝ) * cellVector (P (R (I theta0))) j))
      (Measure.pi (fun _ : Fin n => (P (R (I theta0 + st n • v)) : Measure (Fin k)))))
  let G (v : Vec p) : Measure (CountSpace k) := gaussianCount (cellVector (P theta0)) B lam.toReal v
  let G' (v : Vec (p + 1)) : Measure (CountSpace k) :=
    gaussianCount (cellVector (P (R (I theta0)))) (B.comp R) lam.toReal v
  have hC' (n : ℕ) (v : Vec (p + 1)) : C' n v = C n (R v) := by
    unfold C'
    rw [R.map_add, R.map_smul, hRI]
    exact hpull n (Zc n) (S n (R v))
  have hG' (v : Vec (p + 1)) : G' v = G (R v) := by
    unfold G' G
    rw [hRI]
    rfl
  intro f
  have hc := hclt.1 f
  change Tendsto (fun n : ℕ => ⨆ v : {v : Vec (p + 1) // v ∈ H'},
    |(∫ a, f a ∂(C' n v.val)) - (∫ a, f a ∂(G' v.val))|) atTop (𝓝 0) at hc
  simp only [hC', hG'] at hc
  have hb (m : Measure (CountSpace k)) (hm : IsProbabilityMeasure m) :
      |∫ a, f a ∂m| ≤ ‖f‖ := by
    letI : IsProbabilityMeasure m := hm
    simpa only [Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := m) (f := fun a => f a)
        (Filter.Eventually.of_forall f.norm_coe_le_norm))
  have hbd (n : ℕ) : BddAbove (Set.range (fun v : {v : Vec (p + 1) // v ∈ H'} =>
      |(∫ a, f a ∂(C n (R v.val))) - (∫ a, f a ∂(G (R v.val)))|)) := by
    refine ⟨‖f‖ + ‖f‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hb _ (hC n (R v.val))) (hb _ (hgauss (R v.val))))
  let vh : {v : Vec (p + 1) // v ∈ H'} := ⟨I h, ⟨h, hh, rfl⟩⟩
  have hle (n : ℕ) : |(∫ a, f a ∂(C n h)) - (∫ a, f a ∂(G h))| ≤
      ⨆ v : {v : Vec (p + 1) // v ∈ H'},
        |(∫ a, f a ∂(C n (R v.val))) - (∫ a, f a ∂(G (R v.val)))| := by
    have hv := le_ciSup (hbd n) vh
    change |(∫ a, f a ∂(C n (R (I h)))) - (∫ a, f a ∂(G (R (I h))))| ≤ _ at hv
    simpa only [hRI] using hv
  have hconv : Tendsto (fun n => ∫ a, f a ∂(C n h)) atTop (𝓝 (∫ a, f a ∂nu)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => abs_nonneg _) hle
  apply hconv.congr'
  filter_upwards [hgg] with n hn
  have hW : Zc n = X n := by
    funext y
    apply Subtype.ext
    funext j
    change Z n y j = (X n y).val j
    rw [hX]
    simp only [Z, hn]
  have hS : S n h = sample n := by
    simp only [S, sample, st, s, hn]
  change (∫ a, f a ∂(C n h)) = ∫ a, f a ∂(Measure.map (X n) (sample n))
  simp only [C, hW, hS]
  /- @proof-region region.target-node.session.28f77726fc96645c end -/

end Statlib.Imported

