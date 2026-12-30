import Lean
import ProverJobs.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Vocabulary
import ProverJobs.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.ProvedNodes
import ProverJobs.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Base

namespace PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.QuantumATE

theorem paper_415da7dee9f34bf39a3b1b19ce2fda42
    {n d m : ℕ} (hn : 0 < n)
    {T R : Type*} [Fintype T] [Fintype R]
    {O : R → Type*} [∀ r : R, Fintype (O r)]
    (arms : Finset (T × R))
    (effects : (r : R) → O r → QMatrix d)
    (hPOVM : ∀ r : R, IsPOVM (effects r))
    (design : PMF (Fin n → Arm arms))
    (hPositivity : ∀ (i : Fin n) (g : Arm arms), 0 < armProb design i g)
    (s : T) (hSettings : ∃ r : R, (s, r) ∈ arms)
    (E : Fin m → QMatrix d) (hBasis : IsMeasurementBasis arms effects s E)
    (F : QMatrix d) (hHermitian : F.IsHermitian)
    (p : Fin m → ℝ) (hp : p ∈ measurementMap E '' {rho : QMatrix d | Density rho}) :
    IsLeast (tracePair F '' stateFiber E p) (lower E F p) ∧
    IsGreatest (tracePair F '' stateFiber E p) (upper E F p) ∧
    identifiedSet effects design s E F p = Set.Icc (lower E F p) (upper E F p) ∧
    ∀ value : ℝ, value ∈ Set.Icc (lower E F p) (upper E F p) →
      ∃ rho : QMatrix d, rho ∈ stateFiber E p ∧ tracePair F rho = value ∧
        ∃ pop : Population O arms n d,
          IsCompatiblePopulation effects design s E p pop ∧ meanState pop.rho s = rho
:= by
  /- @proof-region region.root.0d8cd4b447c0 begin -/
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnorm : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hnR
  rcases density_compact_convex_f991092f d with ⟨hcompactD, hconvexD⟩
  have hmeanD (pop : Population O arms n d) : Density (meanState pop.rho s) := by
    have hw : (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hnorm
    have hm := hconvexD.sum_mem (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
      (z := fun i => pop.rho i s) (by intros; positivity) hw (fun i _ => pop.density i s)
    simpa only [meanState, Finset.smul_sum] using hm
  have hrealize (rho : QMatrix d) (hrho : rho ∈ stateFiber E p) :
      ∃ pop : Population O arms n d,
        IsCompatiblePopulation effects design s E p pop ∧ meanState pop.rho s = rho := by
    rcases constant_state_population_14cb8f76 arms effects hPOVM design rho hrho.1 with
      ⟨pop, hadm, hconst⟩
    have hm : meanState pop.rho s = rho := by
      simp only [meanState, hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hnorm, one_smul]
    refine ⟨pop, ⟨hadm, rho, hrho, ?_⟩, hm⟩
    intro g hg y
    rw [observed_average_born_bb35b65d hn arms effects design hPositivity pop hadm g y, hg, hm]
  have hmeanFiber (pop : Population O arms n d)
      (hpop : IsCompatiblePopulation effects design s E p pop) :
      meanState pop.rho s ∈ stateFiber E p := by
    rcases hpop with ⟨hadm, reference, href, hobs⟩
    refine ⟨hmeanD pop, ?_⟩
    change measurementMap E (meanState pop.rho s) = p
    rw [← href.2]
    funext j
    rcases hBasis.1 j with ⟨r, y, har, hE⟩
    let g : Arm arms := ⟨(s, r), har⟩
    change tracePair (E j) (meanState pop.rho s) = tracePair (E j) reference
    rw [hE]
    exact (observed_average_born_bb35b65d hn arms effects design hPositivity pop hadm g y).symm.trans
      (hobs g rfl y)
  have hidentified : identifiedSet effects design s E F p = tracePair F '' stateFiber E p := by
    ext v
    constructor
    · rintro ⟨pop, hpop, hv⟩
      exact ⟨meanState pop.rho s, hmeanFiber pop hpop, hv.symm⟩
    · rintro ⟨rho, hrho, hv⟩
      rcases hrealize rho hrho with ⟨pop, hpop, hm⟩
      exact ⟨pop, hpop, by rw [hm, hv]⟩
  have hfiberNonempty : (stateFiber E p).Nonempty := by
    rcases hp with ⟨rho, hd, he⟩
    exact ⟨rho, hd, he⟩
  have hpairAdd (A X Y : QMatrix d) :
      tracePair A (X + Y) = tracePair A X + tracePair A Y := by
    simp [tracePair, Matrix.mul_add, Matrix.trace_add]
  have hpairSmul (A X : QMatrix d) (a : ℝ) :
      tracePair A (a • X) = a * tracePair A X := by
    simp [tracePair, Matrix.trace_smul]
  have hpairCont (A : QMatrix d) : Continuous (tracePair A) := by
    change Continuous (fun X : QMatrix d => (∑ i : Fin d, ∑ j : Fin d, A i j * X j i).re)
    fun_prop
  have hmeasCont : Continuous (measurementMap E) :=
    continuous_pi (fun j => hpairCont (E j))
  have hfiberCompact : IsCompact (stateFiber E p) := by
    change IsCompact ({rho : QMatrix d | Density rho} ∩ (measurementMap E ⁻¹' {p}))
    exact hcompactD.inter_right (isClosed_singleton.preimage hmeasCont)
  have hfiberConvex : Convex ℝ (stateFiber E p) := by
    intro X hX Y hY a b ha hb hab
    refine ⟨hconvexD hX.1 hY.1 ha hb hab, ?_⟩
    funext j
    change tracePair (E j) (a • X + b • Y) = p j
    have hx : tracePair (E j) X = p j := congrFun hX.2 j
    have hy : tracePair (E j) Y = p j := congrFun hY.2 j
    rw [hpairAdd, hpairSmul, hpairSmul, hx, hy, ← add_mul, hab, one_mul]
  have himageCompact := hfiberCompact.image (hpairCont F)
  have himageNonempty := hfiberNonempty.image (tracePair F)
  obtain ⟨l, hl⟩ := himageCompact.exists_isLeast himageNonempty
  obtain ⟨u, hu⟩ := himageCompact.exists_isGreatest himageNonempty
  have hlo : IsLeast (tracePair F '' stateFiber E p) (lower E F p) := by
    rw [lower, hl.csInf_eq]
    exact hl
  have hup : IsGreatest (tracePair F '' stateFiber E p) (upper E F p) := by
    rw [upper, hu.csSup_eq]
    exact hu
  have hconnected : (tracePair F '' stateFiber E p).OrdConnected :=
    (hfiberConvex.isPreconnected.image (tracePair F) (hpairCont F).continuousOn).ordConnected
  have hinterval : tracePair F '' stateFiber E p = Set.Icc (lower E F p) (upper E F p) := by
    apply Set.Subset.antisymm
    · intro v hv
      exact ⟨hlo.2 hv, hup.2 hv⟩
    · exact hconnected.out hlo.1 hup.1
  refine ⟨hlo, hup, hidentified.trans hinterval, ?_⟩
  intro v hv
  rw [← hinterval] at hv
  rcases hv with ⟨rho, hrho, he⟩
  exact ⟨rho, hrho, he, hrealize rho hrho⟩
  /- @proof-region region.root.0d8cd4b447c0 end -/

end Statlib.Imported

