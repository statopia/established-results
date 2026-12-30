import Lean
import ProverJobs.job_paper_7a89bef7e52a424494ded6432486883a.Vocabulary
import ProverJobs.job_paper_7a89bef7e52a424494ded6432486883a.ProvedNodes
import ProverJobs.job_paper_7a89bef7e52a424494ded6432486883a.Base

namespace PaperProofTasks.job_paper_7a89bef7e52a424494ded6432486883a

open Filter
open scoped Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Calibration24 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Calibration24))
open _root_.PaperProofTasks.job_paper_7a89bef7e52a424494ded6432486883a.Statlib.Imported.Calibration24

theorem paper_7a89bef7e52a424494ded6432486883a
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (hgammaPos : ∀ᶠ n : ℕ in atTop, 0 < gamma (epsilon n) (delta n))
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa)) :
    ∃ r : ℕ → ℝ, (∀ n : ℕ, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 1) ∧
      ∀ n : ℕ,
        let eta : ℝ := r n * gamma (epsilon n) (delta n)
        Real.exp (kappa * eta) ≤ Real.exp (epsilon n) ∧
          profileAllowance kappa eta ≤ delta n
:= by
  /- @proof-region region.root.cc6b6b8f12b7 begin -/
  let A : ℕ → ℝ := fun n => Real.exp (epsilon n) - 1
  let G : ℕ → ℝ := fun n => gamma (epsilon n) (delta n)
  let x : ℕ → ℝ := fun n => kappa * delta n / (1 - kappa)
  have hG (n : ℕ) : G n = A n + delta n := rfl
  have hE (n : ℕ) : 1 ≤ Real.exp (epsilon n) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (hprivacy n).1
  have hA (n : ℕ) : 0 ≤ A n := by
    dsimp [A]
    linarith [hE n]
  have hD (n : ℕ) : 0 ≤ delta n := (hprivacy n).2.1
  have hGn (n : ℕ) : 0 ≤ G n := by rw [hG]; exact add_nonneg (hA n) (hD n)
  have hx (n : ℕ) : 0 ≤ x n :=
    div_nonneg (mul_nonneg hkappa.1 (hD n)) (sub_nonneg.mpr hkappa.2)
  let eta : ℕ → ℝ := fun n =>
    if kappa = 0 then delta n else if kappa = 1 then epsilon n
    else min (epsilon n / kappa) (Real.log (1 + x n) / kappa)
  have hEta (n : ℕ) : 0 ≤ eta n := by
    by_cases h0 : kappa = 0
    · simpa [eta, h0] using hD n
    by_cases h1 : kappa = 1
    · simpa [eta, h0, h1] using (hprivacy n).1
    simp only [eta, if_neg h0, if_neg h1, le_min_iff]
    exact ⟨div_nonneg (hprivacy n).1 hkappa.1,
      div_nonneg (Real.log_nonneg (by linarith [hx n])) hkappa.1⟩
  have hEtaZero (n : ℕ) (hz : G n = 0) : eta n = 0 := by
    rw [hG] at hz
    have hd : delta n = 0 := by linarith [hA n, hD n]
    have he : epsilon n = 0 := by
      have he' : Real.exp (epsilon n) ≤ Real.exp 0 := by
        rw [Real.exp_zero]
        dsimp [A] at hz
        linarith
      exact le_antisymm (Real.exp_le_exp.mp he') (hprivacy n).1
    simp [eta, x, hd, he]
  let r : ℕ → ℝ := fun n => if 0 < G n then eta n / G n else 1
  have hr (n : ℕ) : 0 ≤ r n := by
    by_cases hp : 0 < G n
    · simpa [r, hp] using div_nonneg (hEta n) hp.le
    · simp [r, hp]
  have hrG (n : ℕ) : r n * G n = eta n := by
    by_cases hp : 0 < G n
    · simpa only [r, if_pos hp] using div_mul_cancel₀ (eta n) hp.ne'
    · have hz : G n = 0 := le_antisymm (le_of_not_gt hp) (hGn n)
      simp [hz, hEtaZero n hz]
  have hBounds (n : ℕ) : Real.exp (kappa * eta n) ≤ Real.exp (epsilon n) ∧
      profileAllowance kappa (eta n) ≤ delta n := by
    by_cases h0 : kappa = 0
    · simpa [eta, h0, profileAllowance, phi] using hE n
    by_cases h1 : kappa = 1
    · simpa [eta, h1, profileAllowance] using hD n
    have kp : 0 < kappa := lt_of_le_of_ne hkappa.1 (Ne.symm h0)
    have km : 0 < 1 - kappa := sub_pos.mpr (lt_of_le_of_ne hkappa.2 h1)
    have he : eta n ≤ epsilon n / kappa := by
      simpa only [eta, if_neg h0, if_neg h1] using
        (min_le_left (epsilon n / kappa) (Real.log (1 + x n) / kappa))
    have hd : eta n ≤ Real.log (1 + x n) / kappa := by
      simpa only [eta, if_neg h0, if_neg h1] using
        (min_le_right (epsilon n / kappa) (Real.log (1 + x n) / kappa))
    refine ⟨Real.exp_le_exp.mpr (by rw [mul_comm]; exact (le_div_iff₀ kp).mp he), ?_⟩
    have hexp : Real.exp (kappa * eta n) ≤ 1 + x n := by
      rw [← Real.exp_log (show 0 < 1 + x n by linarith [hx n]), Real.exp_le_exp, mul_comm]
      exact (le_div_iff₀ kp).mp hd
    simp only [profileAllowance, phi, if_neg h0]
    calc
      (1 - kappa) * ((Real.exp (kappa * eta n) - 1) / kappa) ≤
          (1 - kappa) * (x n / kappa) := by
        exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right kp).mpr (by linarith)) km.le
      _ = delta n := by dsimp [x]; field_simp [h0, km.ne']
  have hGl : Tendsto G atTop (𝓝 0) := hgamma
  have hAl : Tendsto A atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGl hA
      (fun n => by rw [hG]; linarith [hD n])
  have hDl : Tendsto delta atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGl hD
      (fun n => by rw [hG]; linarith [hA n])
  have hAs : Tendsto (fun n => A n / G n) atTop (𝓝 kappa) := hkappaLimit
  have hDs : Tendsto (fun n => delta n / G n) atTop (𝓝 (1 - kappa)) := by
    refine Filter.Tendsto.congr' (hgammaPos.mono ?_) (hAs.const_sub 1)
    intro n hp
    change 0 < G n at hp
    change 1 - A n / G n = delta n / G n
    field_simp [hp.ne']
    linarith [hG n]
  let L : ℝ → ℝ := fun t => if t = 0 then 1 else Real.log (1 + t) / t
  have hLmul (t : ℝ) : Real.log (1 + t) = L t * t := by
    by_cases ht : t = 0
    · simp [ht]
    · simp only [L, if_neg ht, div_mul_cancel₀ _ ht]
  have hL : Tendsto L (𝓝 0) (𝓝 1) := by
    have hd : HasDerivAt Real.log (1 : ℝ) 1 := by
      simpa using Real.hasDerivAt_log (show (1 : ℝ) ≠ 0 by norm_num)
    have hs : Tendsto (fun t : ℝ => Real.log (1 + t) / t)
        (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (𝓝 1) := by
      simpa only [Real.log_one, sub_zero, smul_eq_mul, div_eq_inv_mul] using
        hasDerivAt_iff_tendsto_slope_zero.mp hd
    have he : (fun t : ℝ => Real.log (1 + t) / t) =ᶠ[nhdsWithin 0 ({0} : Set ℝ)ᶜ] L := by
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 ({0} : Set ℝ)ᶜ, t ≠ 0 := by
        exact (nhdsWithin_le_iff.mp le_rfl : ({0} : Set ℝ)ᶜ ∈ nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      exact hev.mono (fun t ht => by simp [L, ht])
    have hp : Tendsto L (pure (0 : ℝ)) (𝓝 1) := by
      refine tendsto_pure_left.mpr ?_
      intro s hs'
      simpa [L] using (tendsto_pure_left.mp (show Tendsto (fun _ : ℝ => (1 : ℝ))
        (pure 0) (𝓝 1) from tendsto_const_nhds) s hs')
    have hu := (Filter.Tendsto.congr' he hs).sup hp
    rwa [← nhdsWithin_singleton (0 : ℝ), ← nhdsWithin_union, Set.compl_union_self,
      nhdsWithin_univ] at hu
  have hEL (n : ℕ) : epsilon n = L (A n) * A n := by
    rw [← hLmul]
    have hh : 1 + A n = Real.exp (epsilon n) := by dsimp [A]; ring
    rw [hh, Real.log_exp]
  have hEs : Tendsto (fun n => epsilon n / G n) atTop (𝓝 kappa) := by
    have ht : Tendsto (fun n => L (A n) * (A n / G n)) atTop (𝓝 kappa) := by
      simpa only [one_mul] using (hL.comp hAl).mul hAs
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall ?_) ht
    intro n
    change L (A n) * (A n / G n) = epsilon n / G n
    rw [hEL n]
    ring
  have hrLim : Tendsto r atTop (𝓝 1) := by
    by_cases h0 : kappa = 0
    · have ht : Tendsto (fun n => delta n / G n) atTop (𝓝 1) := by simpa [h0] using hDs
      refine Filter.Tendsto.congr' (hgammaPos.mono ?_) ht
      intro n hp
      change 0 < G n at hp
      simp [r, eta, hp, h0]
    by_cases h1 : kappa = 1
    · have ht : Tendsto (fun n => epsilon n / G n) atTop (𝓝 1) := by simpa [h1] using hEs
      refine Filter.Tendsto.congr' (hgammaPos.mono ?_) ht
      intro n hp
      change 0 < G n at hp
      simp [r, eta, hp, h1]
    have hm : 1 - kappa ≠ 0 := by intro he; apply h1; linarith
    have hxl : Tendsto x atTop (𝓝 0) := by
      simpa only [mul_zero, zero_div] using (hDl.const_mul kappa).div_const (1 - kappa)
    have hLeft : Tendsto (fun n => (epsilon n / G n) / kappa) atTop (𝓝 1) := by
      simpa only [div_self h0] using hEs.div_const kappa
    have hRight : Tendsto (fun n => (L (x n) * (delta n / G n)) / (1 - kappa))
        atTop (𝓝 1) := by
      simpa only [one_mul, div_self hm] using ((hL.comp hxl).mul hDs).div_const (1 - kappa)
    have hLeftEq (n : ℕ) : (epsilon n / G n) / kappa = (epsilon n / kappa) / G n := by ring
    have hRightEq (n : ℕ) (hp : 0 < G n) :
        (L (x n) * (delta n / G n)) / (1 - kappa) = (Real.log (1 + x n) / kappa) / G n := by
      rw [hLmul]
      dsimp [x]
      field_simp [h0, hm, hp.ne'] <;> ring
    have ht := hLeft.min hRight
    simp only [min_self] at ht
    refine Filter.Tendsto.congr' (hgammaPos.mono ?_) ht
    intro n hp
    change 0 < G n at hp
    rw [hLeftEq n, hRightEq n hp]
    simp only [r, eta, if_pos hp, if_neg h0, if_neg h1]
    simp only [min_def, div_le_div_iff_of_pos_right hp]
    split <;> rfl
  refine ⟨r, hr, hrLim, ?_⟩
  · intro n
    change Real.exp (kappa * (r n * G n)) ≤ Real.exp (epsilon n) ∧
      profileAllowance kappa (r n * G n) ≤ delta n
    rw [hrG]
    exact hBounds n
  /- @proof-region region.root.cc6b6b8f12b7 end -/

end Statlib.Imported

