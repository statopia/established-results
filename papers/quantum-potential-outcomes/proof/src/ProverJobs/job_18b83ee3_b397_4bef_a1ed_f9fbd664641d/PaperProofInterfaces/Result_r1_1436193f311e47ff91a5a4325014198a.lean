import Lean
import ProverJobs.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.ExternalNodes.Node_3e52a3c767604d8088aa
import ProverJobs.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Vocabulary
import ProverJobs.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.ProvedNodes
import ProverJobs.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Base

namespace PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d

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
open _root_.PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported.QuantumATE

theorem Sharp_identified_set_for_the_ATE
    {n d m m' : ℕ} (hn : 0 < n)
    {T R : Type*} [Fintype T] [Fintype R]
    {O : R → Type*} [∀ r : R, Fintype (O r)]
    (arms : Finset (T × R))
    (effects : (r : R) → O r → QMatrix d)
    (hPOVM : ∀ r : R, IsPOVM (effects r))
    (rho : Fin n → T → QMatrix d)
    (hDensity : ∀ (i : Fin n) (t : T), Density (rho i t))
    (design : PMF (Fin n → Arm arms))
    (potential : (i : Fin n) → (t : T) → (r : R) → PMF (O r))
    (potentialGiven : (i : Fin n) → (g : Arm arms) →
      (Fin n → Arm arms) → PMF (O g.val.2))
    (observed : Fin n → (Fin n → Arm arms) → PMF (Σ r : R, O r))
    (hBorn : ∀ (i : Fin n) (t : T) (r : R) (y : O r),
      (potential i t r y).toReal = tracePair (effects r y) (rho i t))
    (hConsistency : ∀ (i : Fin n) (g : Arm arms) (gamma : Fin n → Arm arms),
      0 < (design gamma).toReal → gamma i = g → ∀ y : O g.val.2,
        (observed i gamma ⟨g.val.2, y⟩).toReal = (potentialGiven i g gamma y).toReal)
    (hRandomization : ∀ (i : Fin n) (g : Arm arms) (gamma : Fin n → Arm arms),
      0 < (design gamma).toReal → potentialGiven i g gamma = potential i g.val.1 g.val.2)
    (hPositivity : ∀ (i : Fin n) (g : Arm arms), 0 < armProb design i g)
    (s s' : T) (hDistinct : s ≠ s')
    (hSettings : ∃ r : R, (s, r) ∈ arms)
    (hSettings' : ∃ r : R, (s', r) ∈ arms)
    (E : Fin m → QMatrix d) (E' : Fin m' → QMatrix d)
    (hBasis : IsMeasurementBasis arms effects s E)
    (hBasis' : IsMeasurementBasis arms effects s' E')
    (F : QMatrix d) (hHermitian : F.IsHermitian) :
    let p := measurementMap E (meanState rho s)
    let p' := measurementMap E' (meanState rho s')
    contrastSet (n := n) effects (observedAvg design observed) F s s' =
      Set.Icc (lower E F p - upper E' F p') (upper E F p - lower E' F p')
:= by
  /- @proof-region region.root.fe210f61ebc5 begin -/
  focus
    classical
    dsimp only
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hmeanDensity (c : Fin n → T → QMatrix d)
        (hc : ∀ i t, Density (c i t)) (t : T) : Density (meanState c t) := by
      unfold meanState
      refine ⟨(Matrix.posSemidef_sum Finset.univ (fun i _ => (hc i t).1)).smul (by positivity), ?_⟩
      simp only [Matrix.trace_smul, Matrix.trace_sum, fun i => (hc i t).2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hnR]
    have hmeanConst (c : Fin n → T → QMatrix d) (t : T) (X : QMatrix d)
        (hc : ∀ i, c i t = X) : meanState c t = X := by
      simp only [meanState, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hnR]
    have hsub (X Y : QMatrix d) : tracePair F (X - Y) = tracePair F X - tracePair F Y := by
      simp only [tracePair, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hobs := observed_avg_born_mean_e76795dc hn arms effects rho design potential
      potentialGiven observed hBorn hConsistency hRandomization hPositivity
    let p := measurementMap E (meanState rho s)
    let p' := measurementMap E' (meanState rho s')
    let L := lower E F p
    let U := upper E F p
    let L' := lower E' F p'
    let U' := upper E' F p'
    change _ = Set.Icc (L - U') (U - L')
    have hs := hmeanDensity rho hDensity s
    have hs' := hmeanDensity rho hDensity s'
    have hp : p ∈ measurementMap E '' {X | Density X} := ⟨meanState rho s, hs, rfl⟩
    have hp' : p' ∈ measurementMap E' '' {X | Density X} := ⟨meanState rho s', hs', rfl⟩
    have hmarginal :=
      PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.paper_415da7dee9f34bf39a3b1b19ce2fda42
        hn arms effects hPOVM design hPositivity s hSettings E hBasis F hHermitian p hp
    have hmarginal' :=
      PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.paper_415da7dee9f34bf39a3b1b19ce2fda42
        hn arms effects hPOVM design hPositivity s' hSettings' E' hBasis' F hHermitian p' hp'
    have hb (X : QMatrix d) (hX : X ∈ stateFiber E p) : tracePair F X ∈ Set.Icc L U :=
      ⟨hmarginal.1.2 ⟨X, hX, rfl⟩, hmarginal.2.1.2 ⟨X, hX, rfl⟩⟩
    have hb' (Y : QMatrix d) (hY : Y ∈ stateFiber E' p') : tracePair F Y ∈ Set.Icc L' U' :=
      ⟨hmarginal'.1.2 ⟨Y, hY, rfl⟩, hmarginal'.2.1.2 ⟨Y, hY, rfl⟩⟩
    have hrealize (x : ℝ) (hx : x ∈ Set.Icc L U) :
        ∃ X ∈ stateFiber E p, tracePair F X = x := by
      obtain ⟨X, hX, he, _⟩ := hmarginal.2.2.2 x hx
      exact ⟨X, hX, he⟩
    have hrealize' (y : ℝ) (hy : y ∈ Set.Icc L' U') :
        ∃ Y ∈ stateFiber E' p', tracePair F Y = y := by
      obtain ⟨Y, hY, he, _⟩ := hmarginal'.2.2.2 y hy
      exact ⟨Y, hY, he⟩
    have hLU : L ≤ U := hmarginal.2.1.2 hmarginal.1.1
    have hLU' : L' ≤ U' := hmarginal'.2.1.2 hmarginal'.1.1
    have hcoord (X : QMatrix d) (hX : Density X) :
        measurementMap E X = p ↔ ∀ r, (s, r) ∈ arms → ∀ y : O r,
          tracePair (effects r y) X = tracePair (effects r y) (meanState rho s) :=
      available_probabilities_iff_coordinates_4ac36ae2 arms effects s E hBasis X _ hX hs
    have hcoord' (Y : QMatrix d) (hY : Density Y) :
        measurementMap E' Y = p' ↔ ∀ r, (s', r) ∈ arms → ∀ y : O r,
          tracePair (effects r y) Y = tracePair (effects r y) (meanState rho s') :=
      available_probabilities_iff_coordinates_4ac36ae2 arms effects s' E' hBasis' Y _ hY hs'
    ext a
    constructor
    · rintro ⟨c, hc, hagree, ha⟩
      have hmatched (t : T) (r : R) (hg : (t, r) ∈ arms) (y : O r) :
          tracePair (effects r y) (meanState c t) =
            tracePair (effects r y) (meanState rho t) :=
        (hagree ⟨(t, r), hg⟩ y).trans (hobs ⟨(t, r), hg⟩ y)
      have hD := hmeanDensity c hc s
      have hD' := hmeanDensity c hc s'
      obtain ⟨hl, hu⟩ := hb _ ⟨hD, (hcoord _ hD).mpr (hmatched s)⟩
      obtain ⟨hl', hu'⟩ := hb' _ ⟨hD', (hcoord' _ hD').mpr (hmatched s')⟩
      rw [ha, hsub]
      exact ⟨by linarith, by linarith⟩
    · intro ha
      obtain ⟨haL, haU⟩ := ha
      have hxy : ∃ x ∈ Set.Icc L U, ∃ y ∈ Set.Icc L' U', a = x - y := by
        by_cases h : L ≤ a + L'
        · exact ⟨a + L', ⟨h, by linarith⟩, L', ⟨le_rfl, hLU'⟩, by ring⟩
        · exact ⟨L, ⟨le_rfl, hLU⟩, L - a, ⟨by linarith, by linarith⟩, by ring⟩
      obtain ⟨x, hx, y, hy, hval⟩ := hxy
      obtain ⟨X, hX, hFX⟩ := hrealize x hx
      obtain ⟨Y, hY, hFY⟩ := hrealize' y hy
      have hDX : Density X := hX.1
      have hDY : Density Y := hY.1
      let c (i : Fin n) (t : T) := if t = s then X else if t = s' then Y else rho i t
      have hcs : meanState c s = X := hmeanConst c s X (by intro i; simp [c])
      have hcs' : meanState c s' = Y :=
        hmeanConst c s' Y (by intro i; simp [c, Ne.symm hDistinct])
      refine ⟨c, ?_, ?_, ?_⟩
      · intro i t
        by_cases ht : t = s
        · simpa [c, ht] using hDX
        · by_cases ht' : t = s'
          · simpa [c, ht', Ne.symm hDistinct] using hDY
          · simpa [c, ht, ht'] using hDensity i t
      · rintro ⟨⟨t, r⟩, hg⟩ z
        rw [hobs]
        change tracePair (effects r z) (meanState c t) = tracePair (effects r z) (meanState rho t)
        by_cases ht : t = s
        · subst t
          rw [hcs]
          exact (hcoord X hDX).mp hX.2 r hg z
        · by_cases ht' : t = s'
          · subst t
            rw [hcs']
            exact (hcoord' Y hDY).mp hY.2 r hg z
          · have hcother : meanState c t = meanState rho t := by simp [meanState, c, ht, ht']
            rw [hcother]
      · rw [hcs, hcs', hsub, hFX, hFY]
        exact hval
  /- @proof-region region.root.fe210f61ebc5 end -/

end Statlib.Imported

