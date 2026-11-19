import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3849819708_b863e0ae_121503b8
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.RootInstance

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem manual_inter_root_from_high : (∀ (highArm : (∀ (d : ℕ), 2 ≤ d →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (s : ℝ), (d : ℝ) / 2 + 1 < s →
          ∀ (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s 1 →
            ∀ (J : ℕ), 1 ≤ J →
              ∀ (r : ℕ), 1 ≤ r → r ≤ min d (Nat.ceil s - 1) →
                ∀ (M : ℕ), 1 ≤ M →
                  ∃ (W D : ℕ) (N : ReLUNet W D),
                    1 ≤ D ∧
                      W ≤ Wd d ∧
                        (D : ℝ) ≤ B * ((2 : ℝ) ^ J) ^ d +
                            B * (((J : ℝ) + 2) ^ (d - 1)) * ((M : ℝ) + 1) ∧
                          ReLUNet.rho d N ≤ Gds d s ∧
                            ∀ x ∈ unitCube d,
                              |netFun N x - TKr r (2 ^ J) f x| ≤
                                (2 : ℝ) ^ (3 * d) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ *
                                  (2 : ℝ) ^ (-(2 * (M : ℤ))))),
    ∀ (d : ℕ), 1 ≤ d → ∀ s : ℝ, (d : ℝ) / 2 + 1 < s →
      ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧
        ∀ (J : ℕ), 1 ≤ J → ∀ f : (Fin d → ℝ) → ℝ, f ∈ HolderClass d s 1 →
          ∀ (r : ℕ), 1 ≤ r → r ≤ min d (Nat.ceil s - 1) →
            ∀ (L : ℕ), A * ((2 : ℝ) ^ J) ^ d ≤ (L : ℝ) →
              ∃ Phi : (Fin d → ℝ) → ℝ,
                Phi ∈ SSNN d (Wd d) L (Gds d s) ∧
                  sSup {t : ℝ | ∃ x ∈ unitCube d,
                      t = |Phi x - TKr r (2 ^ J) f x|} ≤
                    (2 : ℝ) ^ (3 * d + 2) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ *
                      (2 : ℝ) ^ (-(c * (L : ℝ) / (((J : ℝ) + 2) ^ (d - 1))))
) := by
  /- @proof-region region.native.RootFromHigh begin -/
  intro highArm
  intro d hd s hs
  rcases eq_or_lt_of_le hd with h1 | h2
  · obtain rfl : d = 1 := h1.symm
    exact inter_one_one_dim_root_instance s (by simpa only [Nat.cast_one] using hs)
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨B₂, hB₂1, hB₂⟩ := highArm d hd2
    have hBpos : (0 : ℝ) < B₂ := by linarith
    refine ⟨2 * B₂ * (1 + (3 / 2) ^ (d - 1)), B₂⁻¹, ?_, ?_, ?_⟩
    · have h3 : (0 : ℝ) ≤ (3 / 2) ^ (d - 1) := by positivity
      nlinarith [hB₂1, h3]
    · exact inv_pos.2 hBpos
    · intro J hJ f hf r hr1 hrle L hL
      have hKr1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := by
        have hKnat : (1 : ℕ) ≤ 2 ^ J := by
          have hpos : 0 < 2 ^ J := by positivity
          omega
        exact_mod_cast hKnat
      have hkey : ∀ m : ℕ, 1 ≤ m → 2 * (m + 2) ≤ 3 * 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have h1 : (1 : ℕ) ≤ 2 ^ k := by
            have hpos : 0 < 2 ^ k := by positivity
            omega
          have hp : 3 * 2 ^ (k + 1) = 3 * 2 ^ k + 3 * 2 ^ k := by rw [pow_succ]; ring
          nlinarith [ih, h1, hp]
      have hJ2 : ((J : ℝ) + 2) ≤ (3 / 2) * (2 : ℝ) ^ J := by
        have hc : ((2 * (J + 2) : ℕ) : ℝ) ≤ ((3 * 2 ^ J : ℕ) : ℝ) := by
          exact_mod_cast hkey J hJ
        push_cast at hc
        linarith
      have hJp : (0 : ℝ) < (J : ℝ) + 2 := by positivity
      have hEp : (0 : ℝ) < ((J : ℝ) + 2) ^ (d - 1) := pow_pos hJp (d - 1)
      have hKrnn : (0 : ℝ) ≤ ((2 : ℝ) ^ J) ^ d := by positivity
      have hE1 : ((J : ℝ) + 2) ^ (d - 1) ≤ (3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ d := by
        have ha : ((J : ℝ) + 2) ^ (d - 1) ≤ ((3 / 2) * (2 : ℝ) ^ J) ^ (d - 1) := by
          gcongr
        have hb : ((3 / 2) * (2 : ℝ) ^ J) ^ (d - 1) = (3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ (d - 1) := by
          rw [mul_pow]
        have hc : ((2 : ℝ) ^ J) ^ (d - 1) ≤ ((2 : ℝ) ^ J) ^ d := by
          have hpow : ((2 : ℝ) ^ J) ^ d = ((2 : ℝ) ^ J) ^ (d - 1) * ((2 : ℝ) ^ J) := by
            rw [← pow_succ, show d - 1 + 1 = d by omega]
          rw [hpow]
          nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ J) ^ (d - 1) by positivity, hKr1]
        rw [hb] at ha
        exact le_trans ha (by
          apply mul_le_mul_of_nonneg_left hc
          positivity)
      have hKrpos : (0 : ℝ) < 2 * B₂ := by linarith
      have hQpos : (0 : ℝ) < 2 * B₂ * ((J : ℝ) + 2) ^ (d - 1) := mul_pos hKrpos hEp
      have hQnn : (0 : ℝ) ≤ 2 * B₂ * ((J : ℝ) + 2) ^ (d - 1) := le_of_lt hQpos
      set M : ℕ := ⌊(L : ℝ) / (2 * B₂ * ((J : ℝ) + 2) ^ (d - 1))⌋₊ with hMdef
      have hML : (M : ℝ) ≤ (L : ℝ) / (2 * B₂ * ((J : ℝ) + 2) ^ (d - 1)) := by
        rw [hMdef]
        exact Nat.floor_le (div_nonneg (by positivity) (le_of_lt hQpos))
      have hMlow : (L : ℝ) / (2 * B₂ * ((J : ℝ) + 2) ^ (d - 1)) - 1 < (M : ℝ) := by
        have hh := Nat.lt_floor_add_one ((L : ℝ) / (2 * B₂ * ((J : ℝ) + 2) ^ (d - 1)))
        rw [← hMdef] at hh
        linarith only [hh]
      have hQle : 2 * B₂ * ((J : ℝ) + 2) ^ (d - 1) ≤ (L : ℝ) := by
        have h1 : 2 * B₂ * ((J : ℝ) + 2) ^ (d - 1) ≤ 2 * B₂ * ((3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ d) :=
          mul_le_mul_of_nonneg_left hE1 (le_of_lt hKrpos)
        have hfac : (3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ d ≤ (1 + (3 / 2) ^ (d - 1)) * ((2 : ℝ) ^ J) ^ d := by
          apply mul_le_mul_of_nonneg_right (by linarith) hKrnn
        have h2 : 2 * B₂ * ((3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ d) ≤ (L : ℝ) := by
          have hb : 2 * B₂ * ((3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ d) ≤
              2 * B₂ * ((1 + (3 / 2) ^ (d - 1)) * ((2 : ℝ) ^ J) ^ d) :=
            mul_le_mul_of_nonneg_left hfac (le_of_lt hKrpos)
          linarith only [hL, hb]
        linarith only [h1, h2]
      have hM1 : 1 ≤ M := by
        rw [hMdef]
        apply Nat.le_floor
        push_cast
        rw [le_div_iff₀ hQpos]
        linarith only [hQle]
      obtain ⟨W, D, N, hD0, hW, hDb, hrho, hptw⟩ := hB₂ s hs f hf J hJ r hr1 hrle M hM1
      have hDhalf : B₂ * ((2 : ℝ) ^ J) ^ d + B₂ * ((3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ d) ≤ (L : ℝ) / 2 := by
        linarith only [hL]
      have hEM : B₂ * (((J : ℝ) + 2) ^ (d - 1)) * ((M : ℝ) + 1)
          ≤ (L : ℝ) / 2 + B₂ * ((3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ d) := by
        have hmul : 2 * B₂ * ((J : ℝ) + 2) ^ (d - 1) * (M : ℝ) ≤ (L : ℝ) := by
          have h1 : 2 * B₂ * ((J : ℝ) + 2) ^ (d - 1) * (M : ℝ) ≤
              2 * B₂ * ((J : ℝ) + 2) ^ (d - 1) *
                ((L : ℝ) / (2 * B₂ * ((J : ℝ) + 2) ^ (d - 1))) :=
            mul_le_mul_of_nonneg_left hML hQnn
          have h2 : 2 * B₂ * ((J : ℝ) + 2) ^ (d - 1) *
                ((L : ℝ) / (2 * B₂ * ((J : ℝ) + 2) ^ (d - 1))) = (L : ℝ) := by
            field_simp
          linarith only [h1, h2]
        have h3 : B₂ * ((J : ℝ) + 2) ^ (d - 1) * (M : ℝ) ≤ (L : ℝ) / 2 := by
          linarith only [hmul]
        have h4 : B₂ * ((J : ℝ) + 2) ^ (d - 1) ≤ B₂ * ((3 / 2) ^ (d - 1) * ((2 : ℝ) ^ J) ^ d) :=
          mul_le_mul_of_nonneg_left hE1 (le_of_lt hBpos)
        linarith only [h3, h4]
      have hDL : D ≤ L := by
        have h1 : (D : ℝ) ≤ (L : ℝ) := by linarith only [hDb, hEM, hDhalf]
        exact_mod_cast h1
      have hWd : (1 : ℕ) ≤ Wd d := by
        have h : 0 < Wd d := by
          rw [Wd]
          positivity
        omega
      obtain ⟨N', hN'eq, hN'rho⟩ :=
        statopia_math_node_3849819708_b863e0ae d (Wd d) W D L (Gds d s) N hd hWd hW hD0 hDL hrho
      refine ⟨netFun N', ⟨N', rfl, hN'rho⟩, ?_⟩
      have he : (↑(-(2 * (M : ℤ))) : ℝ) = -(2 * (M : ℝ)) := by
        push_cast
        rfl
      have hz : (2 : ℝ) ^ (-(2 * (M : ℤ))) = (2 : ℝ) ^ (-(2 * (M : ℝ))) := by
        rw [← Real.rpow_intCast, he]
      have hQ2 : 2 * ((L : ℝ) / (2 * B₂ * ((J : ℝ) + 2) ^ (d - 1))) = (L : ℝ) / (B₂ * ((J : ℝ) + 2) ^ (d - 1)) := by
        field_simp
      have hnum : (2 : ℝ) ^ (-(2 * (M : ℝ))) ≤
          4 * (2 : ℝ) ^ (-((L : ℝ) / (B₂ * ((J : ℝ) + 2) ^ (d - 1)))) := by
        have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        have hsplit : (2 : ℝ) ^ ((2 : ℝ) - (L : ℝ) / (B₂ * ((J : ℝ) + 2) ^ (d - 1))) =
            4 * (2 : ℝ) ^ (-((L : ℝ) / (B₂ * ((J : ℝ) + 2) ^ (d - 1)))) := by
          rw [show (2 : ℝ) - (L : ℝ) / (B₂ * ((J : ℝ) + 2) ^ (d - 1)) =
              (2 : ℝ) + (-((L : ℝ) / (B₂ * ((J : ℝ) + 2) ^ (d - 1)))) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), h4]
        rw [← hsplit]
        refine (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 ?_
        linarith only [hMlow, hQ2]
      have hceq : B₂⁻¹ * (L : ℝ) / ((J : ℝ) + 2) ^ (d - 1) = (L : ℝ) / (B₂ * ((J : ℝ) + 2) ^ (d - 1)) := by
        field_simp
      have hCn : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * d) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ := by positivity
      have hfin : (2 : ℝ) ^ (3 * d) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ * (2 : ℝ) ^ (-(2 * (M : ℝ)))
          ≤ (2 : ℝ) ^ (3 * d + 2) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ *
              (2 : ℝ) ^ (-(B₂⁻¹ * (L : ℝ) / ((J : ℝ) + 2) ^ (d - 1))) := by
        rw [hceq]
        have hpow : (2 : ℝ) ^ (3 * d + 2) = 4 * (2 : ℝ) ^ (3 * d) := by
          rw [pow_add]
          ring
        rw [hpow]
        have h4 := mul_le_mul_of_nonneg_left hnum hCn
        linarith only [h4]
      apply csSup_le
      · refine ⟨_, 0, ?_, rfl⟩
        exact ⟨fun i => le_refl 0, fun i => zero_le_one⟩
      · rintro t ⟨x, hx, rfl⟩
        rw [hN'eq x hx]
        have h1 : |netFun N x - TKr r (2 ^ J) f x| ≤
            (2 : ℝ) ^ (3 * d) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ * (2 : ℝ) ^ (-(2 * (M : ℤ))) :=
          hptw x hx
        rw [hz] at h1
        linarith only [h1, hfin]
  /- @proof-region region.native.RootFromHigh end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.manual_inter_root_from_high

