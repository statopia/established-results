import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_3887893880_2c0f0260_5df28bb5

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_691698061_ff3eefcf : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (Ad Ads cd cds kappa5 kappa6 C3 : ℝ)
    (hAd : 1 ≤ Ad) (hAds : 1 ≤ Ads) (hcd : 0 < cd) (hcds : 0 < cds)
    (hk5 : 0 ≤ kappa5) (hk6 : 0 ≤ kappa6)
    (hC3 : max (max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)))
        (max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds)) ≤ C3)
    (J : ℕ) (hJ : 1 ≤ J),
    let K : ℕ := 2 ^ J
    let LK : ℕ := Nat.ceil (C3 * (K : ℝ) ^ d * Real.logb 2 (2 * (K : ℝ)))
    Ad * (K : ℝ) ^ d ≤ (LK : ℝ) ∧
      Ads * (K : ℝ) ^ d ≤ (LK : ℝ) ∧
      s * (J : ℝ) ≤ cd * (LK : ℝ) / ((J : ℝ) + 1) ^ d ∧
      s * (J : ℝ) + kappa5 ≤ cd * (LK : ℝ) / ((J : ℝ) + 2) ^ (d - 1) ∧
      s * (J : ℝ) + kappa6 ≤ cds * (LK : ℝ) / (K : ℝ) ^ d := by
  /- @proof-region region.target-node.session.7b85f18dde426ad9 begin -/
  intro d hd s hs Ad Ads cd cds kappa5 kappa6 C3 hAd hAds hcd hcds hk5 hk6 hC3 J hJ
  dsimp only
  set K : ℕ := 2 ^ J with hKdef
  set LK : ℕ := Nat.ceil (C3 * (K : ℝ) ^ d * Real.logb 2 (2 * (K : ℝ))) with hLKdef
  have hs0 : 0 < s := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    linarith
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := by linarith
  have hJ1pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  have hKcast : (K : ℝ) = (2 : ℝ) ^ J := by simp [hKdef]
  have hJK : J ≤ K := by
    rw [hKdef]
    have h : ∀ n : ℕ, n ≤ 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
        have hsp : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
        omega
    exact h J
  have hJ1K : J + 1 ≤ K := by
    rw [hKdef]
    have h : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
        have hsp : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
        omega
    exact h J
  have hK1 : 1 ≤ K := by omega
  have hKge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hJKr : (J : ℝ) ≤ (K : ℝ) := by exact_mod_cast hJK
  have hJ1Kr : (J : ℝ) + 1 ≤ (K : ℝ) := by
    have h : ((J + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hJ1K
    push_cast at h
    linarith
  have hKd0 : (0 : ℝ) ≤ (K : ℝ) ^ d := by positivity
  have hlog : Real.logb 2 (2 * (K : ℝ)) = (J : ℝ) + 1 := by
    have h2K : (2 : ℝ) * (K : ℝ) = (2 : ℝ) ^ (J + 1) := by
      rw [hKcast, pow_succ]
      ring
    rw [h2K]
    have hp := Real.logb_pow (2 : ℝ) (2 : ℝ) (J + 1)
    rw [hp]
    push_cast
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  have hceil : C3 * (K : ℝ) ^ d * Real.logb 2 (2 * (K : ℝ)) ≤ (LK : ℝ) := by
    rw [hLKdef]
    exact Nat.le_ceil _
  have hceil' : C3 * (K : ℝ) ^ d * ((J : ℝ) + 1) ≤ (LK : ℝ) := by
    have h := hceil
    rwa [hlog] at h
  have hAdC3 : Ad ≤ C3 := by
    have h1 : Ad ≤ max Ad Ads := le_max_left _ _
    have h2 : max Ad Ads ≤ max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)) := le_max_left _ _
    have h3 : max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)) ≤
        max (max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)))
          (max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds)) :=
      le_max_left _ _
    linarith
  have hAdsC3 : Ads ≤ C3 := by
    have h1 : Ads ≤ max Ad Ads := le_max_right _ _
    have h2 : max Ad Ads ≤ max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)) := le_max_left _ _
    have h3 : max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)) ≤
        max (max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)))
          (max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds)) :=
      le_max_left _ _
    linarith
  have h2C3 : (2 : ℝ) ≤ C3 := by
    have h1 : (2 : ℝ) ≤ max 2 (s * (2 : ℝ) ^ d / cd) := le_max_left _ _
    have h2 : max 2 (s * (2 : ℝ) ^ d / cd) ≤ max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)) :=
      le_max_right _ _
    have h3 : max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)) ≤
        max (max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)))
          (max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds)) :=
      le_max_left _ _
    linarith
  have hscd : s * (2 : ℝ) ^ d / cd ≤ C3 := by
    have h1 : s * (2 : ℝ) ^ d / cd ≤ max 2 (s * (2 : ℝ) ^ d / cd) := le_max_right _ _
    have h2 : max 2 (s * (2 : ℝ) ^ d / cd) ≤ max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)) :=
      le_max_right _ _
    have h3 : max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)) ≤
        max (max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)))
          (max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds)) :=
      le_max_left _ _
    linarith
  have hk5C3 : (s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd ≤ C3 := by
    have h1 : (s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd ≤
        max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds) := le_max_left _ _
    have h2 : max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds) ≤
        max (max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)))
          (max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds)) :=
      le_max_right _ _
    linarith
  have hk6C3 : (s + kappa6) / cds ≤ C3 := by
    have h1 : (s + kappa6) / cds ≤
        max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds) := le_max_right _ _
    have h2 : max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds) ≤
        max (max (max Ad Ads) (max 2 (s * (2 : ℝ) ^ d / cd)))
          (max ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1) / cd) ((s + kappa6) / cds)) :=
      le_max_right _ _
    linarith
  have hC30 : (0 : ℝ) ≤ C3 := le_trans (by norm_num : (0 : ℝ) ≤ 2) h2C3
  have hJ1ge : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith
  have hi1 : Ad * (K : ℝ) ^ d ≤ (LK : ℝ) := by
    have a1 : Ad * (K : ℝ) ^ d ≤ C3 * (K : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hAdC3 hKd0
    have a2 : C3 * (K : ℝ) ^ d ≤ C3 * (K : ℝ) ^ d * ((J : ℝ) + 1) := by
      calc C3 * (K : ℝ) ^ d = C3 * (K : ℝ) ^ d * 1 := by ring
        _ ≤ C3 * (K : ℝ) ^ d * ((J : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hJ1ge (mul_nonneg hC30 hKd0)
    linarith [a1, a2, hceil']
  have hi2 : Ads * (K : ℝ) ^ d ≤ (LK : ℝ) := by
    have a1 : Ads * (K : ℝ) ^ d ≤ C3 * (K : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hAdsC3 hKd0
    have a2 : C3 * (K : ℝ) ^ d ≤ C3 * (K : ℝ) ^ d * ((J : ℝ) + 1) := by
      calc C3 * (K : ℝ) ^ d = C3 * (K : ℝ) ^ d * 1 := by ring
        _ ≤ C3 * (K : ℝ) ^ d * ((J : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hJ1ge (mul_nonneg hC30 hKd0)
    linarith [a1, a2, hceil']
  have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hpowK : (K : ℝ) ^ d = (K : ℝ) ^ (d - 1) * (K : ℝ) := by
    have h := pow_succ (K : ℝ) (d - 1)
    rw [hsub] at h
    exact h
  have hpowJ : ((J : ℝ) + 1) ^ d = ((J : ℝ) + 1) ^ (d - 1) * ((J : ℝ) + 1) := by
    have h := pow_succ ((J : ℝ) + 1) (d - 1)
    rw [hsub] at h
    exact h
  have hKdm1le : (K : ℝ) ^ (d - 1) ≤ (K : ℝ) ^ d := by
    rw [hpowK]
    calc (K : ℝ) ^ (d - 1) = (K : ℝ) ^ (d - 1) * 1 := by ring
      _ ≤ (K : ℝ) ^ (d - 1) * (K : ℝ) := mul_le_mul_of_nonneg_left hKge (by positivity)
  have hcdC3 : s * (2 : ℝ) ^ d ≤ cd * C3 := by
    have h := (div_le_iff₀ hcd).mp hscd
    linarith
  have h2d1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
    have h : (1 : ℕ) ≤ 2 ^ d := by
      have hp : 0 < 2 ^ d := pow_pos (by norm_num : (0 : ℕ) < 2) d
      omega
    exact_mod_cast h
  have hmono1 : ((J : ℝ) + 1) ^ (d - 1) ≤ (K : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (J : ℝ) + 1) hJ1Kr (d - 1)
  have hAK : (J : ℝ) * ((J : ℝ) + 1) ^ (d - 1) ≤ (K : ℝ) ^ d := by
    have e1 : (J : ℝ) * ((J : ℝ) + 1) ^ (d - 1) ≤ (K : ℝ) * ((J : ℝ) + 1) ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hJKr (by positivity)
    have e2 : (K : ℝ) * ((J : ℝ) + 1) ^ (d - 1) ≤ (K : ℝ) * (K : ℝ) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left hmono1 (by positivity)
    have e3 : (K : ℝ) * (K : ℝ) ^ (d - 1) = (K : ℝ) ^ d := by
      rw [hpowK]
      ring
    linarith [e1, e2, e3]
  have hAK2 : (J : ℝ) * ((J : ℝ) + 1) ^ (d - 1) ≤ (2 : ℝ) ^ d * (K : ℝ) ^ d := by
    have e1 : (K : ℝ) ^ d ≤ (2 : ℝ) ^ d * (K : ℝ) ^ d := by
      calc (K : ℝ) ^ d = (K : ℝ) ^ d * 1 := by ring
        _ ≤ (K : ℝ) ^ d * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_left h2d1 hKd0
        _ = (2 : ℝ) ^ d * (K : ℝ) ^ d := by ring
    linarith [hAK, e1]
  have hkey2 : s * (J : ℝ) * ((J : ℝ) + 1) ^ (d - 1) ≤ cd * C3 * (K : ℝ) ^ d := by
    have e1 : s * ((J : ℝ) * ((J : ℝ) + 1) ^ (d - 1)) ≤ s * ((2 : ℝ) ^ d * (K : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_left hAK2 (le_of_lt hs0)
    have e2 : s * ((2 : ℝ) ^ d * (K : ℝ) ^ d) = (s * (2 : ℝ) ^ d) * (K : ℝ) ^ d := by ring
    have e3 : (s * (2 : ℝ) ^ d) * (K : ℝ) ^ d ≤ (cd * C3) * (K : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hcdC3 hKd0
    linarith [e1, e2, e3]
  have hden1 : (0 : ℝ) < ((J : ℝ) + 1) ^ d := by positivity
  have hii : s * (J : ℝ) ≤ cd * (LK : ℝ) / ((J : ℝ) + 1) ^ d := by
    rw [le_div_iff₀ hden1]
    have hcdP : cd * (C3 * (K : ℝ) ^ d * ((J : ℝ) + 1)) ≤ cd * (LK : ℝ) :=
      mul_le_mul_of_nonneg_left hceil' (le_of_lt hcd)
    have hfin : s * (J : ℝ) * ((J : ℝ) + 1) ^ (d - 1) * ((J : ℝ) + 1) ≤
        cd * C3 * (K : ℝ) ^ d * ((J : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hkey2 (le_of_lt hJ1pos)
    have hexp : s * (J : ℝ) * ((J : ℝ) + 1) ^ d =
        s * (J : ℝ) * ((J : ℝ) + 1) ^ (d - 1) * ((J : ℝ) + 1) := by
      rw [hpowJ]
      ring
    have hmid : cd * C3 * (K : ℝ) ^ d * ((J : ℝ) + 1) =
        cd * (C3 * (K : ℝ) ^ d * ((J : ℝ) + 1)) := by ring
    linarith [hcdP, hfin, hexp, hmid]
  have hkey3 : ((J : ℝ) + 2) ^ (d - 1) ≤ (2 : ℝ) ^ (2 * d - 1) * (K : ℝ) ^ d := by
    have hbase : (J : ℝ) + 2 ≤ 2 * (K : ℝ) := by linarith
    have h1 : ((J : ℝ) + 2) ^ (d - 1) ≤ (2 * (K : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (J : ℝ) + 2) hbase (d - 1)
    have h2 : (2 * (K : ℝ)) ^ (d - 1) = (2 : ℝ) ^ (d - 1) * (K : ℝ) ^ (d - 1) := by
      rw [mul_pow]
    have h3 : (2 : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (2 * d - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : d - 1 ≤ 2 * d - 1)
    have h4 : (2 : ℝ) ^ (d - 1) * (K : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (2 * d - 1) * (K : ℝ) ^ d := by
      have e1 : (2 : ℝ) ^ (d - 1) * (K : ℝ) ^ (d - 1) ≤
          (2 : ℝ) ^ (2 * d - 1) * (K : ℝ) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have e2 : (2 : ℝ) ^ (2 * d - 1) * (K : ℝ) ^ (d - 1) ≤
          (2 : ℝ) ^ (2 * d - 1) * (K : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hKdm1le (by positivity)
      linarith
    linarith [h1, h2, h4]
  have hsk : s * (J : ℝ) + kappa5 ≤ (s + kappa5) * ((J : ℝ) + 1) := by
    have h1 : 0 ≤ kappa5 * (J : ℝ) := mul_nonneg hk5 hJ0
    have h3 : (s + kappa5) * ((J : ℝ) + 1) = s * (J : ℝ) + kappa5 + (s + kappa5 * (J : ℝ)) := by
      ring
    linarith
  have hden3 : (0 : ℝ) < ((J : ℝ) + 2) ^ (d - 1) := by positivity
  have hiii : s * (J : ℝ) + kappa5 ≤ cd * (LK : ℝ) / ((J : ℝ) + 2) ^ (d - 1) := by
    rw [le_div_iff₀ hden3]
    have hstep1 : (s * (J : ℝ) + kappa5) * ((J : ℝ) + 2) ^ (d - 1) ≤
        ((s + kappa5) * ((J : ℝ) + 1)) * ((J : ℝ) + 2) ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hsk (by positivity)
    have hpd : (s + kappa5) * (2 : ℝ) ^ (2 * d - 1) ≤ cd * C3 := by
      have h := (div_le_iff₀ hcd).mp hk5C3
      linarith
    have hstep2 : ((s + kappa5) * ((J : ℝ) + 1)) * ((J : ℝ) + 2) ^ (d - 1) ≤
        ((s + kappa5) * ((J : ℝ) + 1)) * ((2 : ℝ) ^ (2 * d - 1) * (K : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_left hkey3 (by positivity)
    have hstep3 : ((s + kappa5) * ((J : ℝ) + 1)) * ((2 : ℝ) ^ (2 * d - 1) * (K : ℝ) ^ d) =
        ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1)) * ((J : ℝ) + 1) * (K : ℝ) ^ d := by ring
    have hstep4 : ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1)) * ((J : ℝ) + 1) * (K : ℝ) ^ d ≤
        (cd * C3) * ((J : ℝ) + 1) * (K : ℝ) ^ d := by
      calc ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1)) * ((J : ℝ) + 1) * (K : ℝ) ^ d
          = ((s + kappa5) * (2 : ℝ) ^ (2 * d - 1)) * (((J : ℝ) + 1) * (K : ℝ) ^ d) := by ring
        _ ≤ (cd * C3) * (((J : ℝ) + 1) * (K : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hpd (by positivity)
        _ = (cd * C3) * ((J : ℝ) + 1) * (K : ℝ) ^ d := by ring
    have hstep5 : (cd * C3) * ((J : ℝ) + 1) * (K : ℝ) ^ d =
        cd * (C3 * (K : ℝ) ^ d * ((J : ℝ) + 1)) := by ring
    have hcdP : cd * (C3 * (K : ℝ) ^ d * ((J : ℝ) + 1)) ≤ cd * (LK : ℝ) :=
      mul_le_mul_of_nonneg_left hceil' (le_of_lt hcd)
    linarith [hstep1, hstep2, hstep3, hstep4, hstep5, hcdP]
  have hcdsC3 : s + kappa6 ≤ cds * C3 := by
    have h := (div_le_iff₀ hcds).mp hk6C3
    linarith
  have hsk6 : s * (J : ℝ) + kappa6 ≤ (s + kappa6) * ((J : ℝ) + 1) := by
    have h1 : 0 ≤ kappa6 * (J : ℝ) := mul_nonneg hk6 hJ0
    have h3 : (s + kappa6) * ((J : ℝ) + 1) = s * (J : ℝ) + kappa6 + (s + kappa6 * (J : ℝ)) := by
      ring
    linarith
  have hden4 : (0 : ℝ) < (K : ℝ) ^ d := by positivity
  have hiv : s * (J : ℝ) + kappa6 ≤ cds * (LK : ℝ) / (K : ℝ) ^ d := by
    rw [le_div_iff₀ hden4]
    have hstep1 : (s * (J : ℝ) + kappa6) * (K : ℝ) ^ d ≤
        ((s + kappa6) * ((J : ℝ) + 1)) * (K : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hsk6 (by positivity)
    have hstep2 : ((s + kappa6) * ((J : ℝ) + 1)) * (K : ℝ) ^ d =
        ((s + kappa6) * (K : ℝ) ^ d) * ((J : ℝ) + 1) := by ring
    have hstep3 : ((s + kappa6) * (K : ℝ) ^ d) * ((J : ℝ) + 1) ≤
        ((cds * C3) * (K : ℝ) ^ d) * ((J : ℝ) + 1) := by
      calc ((s + kappa6) * (K : ℝ) ^ d) * ((J : ℝ) + 1)
          = (s + kappa6) * ((K : ℝ) ^ d * ((J : ℝ) + 1)) := by ring
        _ ≤ (cds * C3) * ((K : ℝ) ^ d * ((J : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcdsC3 (by positivity)
        _ = ((cds * C3) * (K : ℝ) ^ d) * ((J : ℝ) + 1) := by ring
    have hstep4 : ((cds * C3) * (K : ℝ) ^ d) * ((J : ℝ) + 1) =
        cds * (C3 * (K : ℝ) ^ d * ((J : ℝ) + 1)) := by ring
    have hcdsP : cds * (C3 * (K : ℝ) ^ d * ((J : ℝ) + 1)) ≤ cds * (LK : ℝ) :=
      mul_le_mul_of_nonneg_left hceil' (le_of_lt hcds)
    linarith [hstep1, hstep2, hstep3, hstep4, hcdsP]
  exact ⟨hi1, hi2, hii, hiii, hiv⟩
  /- @proof-region region.target-node.session.7b85f18dde426ad9 end -/

end Statlib.Imported

