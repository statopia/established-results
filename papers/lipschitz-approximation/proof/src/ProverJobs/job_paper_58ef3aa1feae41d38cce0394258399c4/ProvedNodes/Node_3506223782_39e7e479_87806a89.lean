import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1361025817_6f8df5b5_2b1c044a
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1950561857_42d8a209_d287998d

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3506223782_39e7e479 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (w : Fin d → ℕ) (q : ℝ) (hq_pos : 0 < q) (hq_gt_one : 1 < q) (hq_lt_two : q < 2)
    (hq_s : ((∑ j : Fin d, w j : ℕ) : ℝ) + q < s)
    (k : Fin d) (t : ℝ) (ht : |t| ≤ 1)
    (y : Fin d → ℝ) (hy : y ∈ unitCube d)
    (hy_neg : (fun j : Fin d => if j = k then y j - t else y j) ∈ unitCube d)
    (hy_pos : (fun j : Fin d => if j = k then y j + t else y j) ∈ unitCube d),
    |partialDeriv w f y -
        (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j) -
        (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j)| ≤
      |t| ^ q := by
  /- @proof-region region.target-node.session.49b23680da8d0d6c begin -/
  intro d hd s hs f hf w q hq_pos hq_gt_one hq_lt_two hq_s k t ht y hy hy_neg hy_pos
  have hw1 : ((∑ j : Fin d, w j : ℕ) : ℝ) + 1 < s := by linarith
  set v : Fin d → ℕ := w + Pi.single k (1 : ℕ) with hv
  have hsingle : (∑ j : Fin d, (Pi.single k (1 : ℕ) : Fin d → ℕ) j) = 1 := by
    have h := Finset.sum_eq_single (s := Finset.univ)
      (f := fun j : Fin d => (Pi.single k (1 : ℕ) : Fin d → ℕ) j)
      (a := k) (fun b _ hb => by simp [Ne.symm hb]) (fun hc => by simp at hc)
    simpa using h
  have hsumN : (∑ j : Fin d, v j) = (∑ j : Fin d, w j) + 1 := by
    have hcongr : (∑ j : Fin d, v j) = ∑ j : Fin d, (w j + (Pi.single k (1 : ℕ) : Fin d → ℕ) j) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hv]
      rfl
    rw [hcongr, Finset.sum_add_distrib, hsingle]
  have hsum : ((∑ j : Fin d, v j : ℕ) : ℝ) = ((∑ j : Fin d, w j : ℕ) : ℝ) + 1 := by
    rw [hsumN]; push_cast; ring
  have hp_s : ((∑ j : Fin d, v j : ℕ) : ℝ) + (q - 1) < s := by
    rw [hsum]; linarith
  set g : (Fin d → ℝ) → ℝ := partialDeriv w f with hgdef
  set hh : (Fin d → ℝ) → ℝ := partialDeriv v f with hhdef
  have hh_eq : hh = partialDeriv (w + Pi.single k (1 : ℕ)) f := by
    rw [hhdef, hv]
  set e : Fin d → ℝ := Pi.single k (1 : ℝ) with hedef
  set Z : ℝ → Fin d → ℝ := fun τ => y + τ • e with hZdef
  have hYpos : (fun j : Fin d => if j = k then y j + t else y j) = Z t := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [Z, e]
    · simp [Z, e, hj]
  have hYneg : (fun j : Fin d => if j = k then y j - t else y j) = Z (-t) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp [Z, e]; ring
    · simp [Z, e, hj]
  have hZ0 : Z 0 = y := by
    funext j; simp [Z]
  have hZadd : ∀ (r u : ℝ), Z (r + u) = fun j : Fin d => if j = k then Z r j + u else Z r j := by
    intro r u
    funext j
    by_cases hj : j = k
    · subst hj; simp [Z, e]; ring
    · simp [Z, e, hj]
  have hZmem : ∀ (τ : ℝ), |τ| ≤ |t| → Z τ ∈ unitCube d := by
    have hpos1 : (0 : ℝ) ≤ y k + t := by
      have hp := hy_pos k
      simpa using hp.1
    have hpos2 : y k + t ≤ 1 := by
      have hp := hy_pos k
      simpa using hp.2
    have hneg1 : (0 : ℝ) ≤ y k - t := by
      have hp := hy_neg k
      simpa using hp.1
    have hneg2 : y k - t ≤ 1 := by
      have hp := hy_neg k
      simpa using hp.2
    have hty : |t| ≤ y k := by
      rw [abs_le]
      constructor <;> linarith
    have hty' : |t| ≤ 1 - y k := by
      rw [abs_le]
      constructor <;> linarith
    intro τ hτ
    have hτ1 : -|t| ≤ τ := (abs_le.mp hτ).1
    have hτ2 : τ ≤ |t| := (abs_le.mp hτ).2
    intro j
    by_cases hj : j = k
    · have hZk : Z τ k = y k + τ := by simp [Z, e]
      rw [hj, hZk]
      exact ⟨by linarith, by linarith⟩
    · have hyj := hy j
      simpa [Z, e, Ne.symm hj] using hyj
  have hinc : ∀ (r u : ℝ), |u| ≤ 1 → |r| ≤ |t| → |r + u| ≤ |t| →
      |hh (Z (r + u)) - hh (Z r)| ≤ |u| ^ (q - 1) := by
    intro r u hu hr hru
    have key := statopia_math_node_1950561857_42d8a209 d hd s hs f hf v (q - 1)
      (by linarith) (by linarith) hp_s k u hu (Z r) (Z (r + u)) (hZmem r hr) (hZmem (r + u) hru)
      (hZadd r u)
    simpa [hhdef] using key
  have hγ : holderExp s ≤ 1 := by
    have h1 : (holderOrder s : ℝ) = (Int.ceil s : ℝ) - 1 := by
      have h0 : (0 : ℤ) < Int.ceil s := by
        have h1 : (0 : ℝ) < (Int.ceil s : ℝ) := lt_of_lt_of_le hs (Int.le_ceil s)
        exact_mod_cast h1
      have hnn : (0 : ℤ) ≤ Int.ceil s - 1 := by omega
      have h3 : ((Int.ceil s - 1).toNat : ℤ) = Int.ceil s - 1 := Int.toNat_of_nonneg hnn
      have h2 : ((Int.ceil s - 1).toNat : ℝ) = (Int.ceil s : ℝ) - 1 := by
        exact_mod_cast h3
      simpa [holderOrder] using h2
    have h2 : s ≤ (Int.ceil s : ℝ) := Int.le_ceil s
    unfold holderExp
    linarith
  have hord : (∑ j : Fin d, w j) < holderOrder s := by
    have hse : s = (holderOrder s : ℝ) + holderExp s := by
      unfold holderExp; ring
    have hlt : ((∑ j : Fin d, w j : ℕ) : ℝ) < (holderOrder s : ℝ) := by linarith
    exact_mod_cast hlt
  have hordv : (∑ j : Fin d, v j) ≤ holderOrder s := by
    rw [hsumN]
    omega
  have hcont_g : ContinuousOn g (unitCube d) := by
    rw [hgdef]
    exact (hf.1 w hord).continuousOn
  have hZsingle : ∀ u : ℝ, Z u = y + Pi.single k u := by
    intro u
    funext j
    by_cases hj : j = k
    · rw [hj]; simp [Z, e]
    · simp [Z, e, Ne.symm hj]
  have hZderiv : ∀ τ : ℝ, HasDerivAt Z e τ := by
    intro τ
    have h1 : HasDerivAt (fun u : ℝ => (Pi.single k u : Fin d → ℝ))
        ((Pi.single k (1 : ℝ) : Fin d → ℝ)) τ := by
      simpa using hasDerivAt_single (i := k) (y := τ)
    have h2 : HasDerivAt (fun u : ℝ => y + (Pi.single k u : Fin d → ℝ))
        ((Pi.single k (1 : ℝ) : Fin d → ℝ)) τ :=
      (hasDerivAt_const_add_iff (f := fun u : ℝ => (Pi.single k u : Fin d → ℝ))
        (f' := (Pi.single k (1 : ℝ) : Fin d → ℝ)) (x := τ) y).mpr h1
    have h3 : (fun u : ℝ => y + (Pi.single k u : Fin d → ℝ)) = Z :=
      funext (fun u => (hZsingle u).symm)
    rw [h3] at h2
    simpa [hedef] using h2
  have hbridge : ∀ x ∈ unitCube d, fderivWithin ℝ g (unitCube d) x e = hh x := by
    intro x hx
    have key := statopia_math_node_1361025817_6f8df5b5 d hd s hs f hf w hw1 k x hx
    rw [show partialDeriv (w + Pi.single k (1 : ℕ)) f = hh from hh_eq.symm] at key
    rw [show g = partialDeriv w f from hgdef, show e = Pi.single k (1 : ℝ) from hedef]
    exact key
  have hderiv : ∀ τ : ℝ, |τ| < |t| → HasDerivAt (fun τ => g (Z τ)) (hh (Z τ)) τ := by
    intro τ hτ
    obtain ⟨hτ1, hτ2⟩ := abs_lt.mp hτ
    have hZτ : Z τ ∈ unitCube d := hZmem τ (le_of_lt hτ)
    have hfd : HasFDerivWithinAt g (fderivWithin ℝ g (unitCube d) (Z τ)) (unitCube d) (Z τ) :=
      ((hf.1 w hord) (Z τ) hZτ).hasFDerivWithinAt
    have hev : ∀ᶠ x' in nhds τ, Z x' ∈ unitCube d := by
      filter_upwards [Ioo_mem_nhds hτ1 hτ2] with x' hx'
      exact hZmem x' (le_of_lt (abs_lt.mpr hx'))
    have hkey := hfd.comp_hasDerivAt τ (hZderiv τ) hev
    have hval : fderivWithin ℝ g (unitCube d) (Z τ) e = hh (Z τ) := hbridge (Z τ) hZτ
    rw [hval] at hkey
    simpa [Function.comp] using hkey
  have hcontZ : ContinuousOn (fun τ => g (Z τ)) (Set.Icc (-|t|) |t|) := by
    have hZc : Continuous Z :=
      continuous_iff_continuousAt.mpr (fun τ => (hZderiv τ).continuousAt)
    have hmap : Set.MapsTo Z (Set.Icc (-|t|) |t|) (unitCube d) :=
      fun τ hτ => hZmem τ (abs_le.mpr hτ)
    have h := ContinuousOn.comp hcont_g hZc.continuousOn hmap
    simpa [Function.comp] using h
  have hMVT_pos : (0 : ℝ) < |t| → ∃ ξ ∈ Set.Ioo (0 : ℝ) |t|, g (Z |t|) - g y = |t| * hh (Z ξ) := by
    intro hpos
    have hcont' : ContinuousOn (fun τ => g (Z τ)) (Set.Icc (0 : ℝ) |t|) :=
      hcontZ.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
    have hd' : ∀ x ∈ Set.Ioo (0 : ℝ) |t|, HasDerivAt (fun τ => g (Z τ)) (hh (Z x)) x := by
      intro x hx
      exact hderiv x (by rw [abs_lt]; exact ⟨by linarith [hx.1], hx.2⟩)
    obtain ⟨c, hc, hceq⟩ :=
      exists_hasDerivAt_eq_slope (fun τ => g (Z τ)) (fun τ => hh (Z τ)) hpos hcont' hd'
    have hne : (|t| : ℝ) ≠ 0 := ne_of_gt hpos
    rw [hZ0, sub_zero] at hceq
    refine ⟨c, hc, ?_⟩
    have hmul : |t| * hh (Z c) = g (Z |t|) - g y := by
      rw [hceq]; field_simp
    linarith [hmul]
  have hMVT_neg : (0 : ℝ) < |t| →
      ∃ η ∈ Set.Ioo (0 : ℝ) |t|, g y - g (Z (-|t|)) = |t| * hh (Z (-η)) := by
    intro hpos
    have hcont' : ContinuousOn (fun τ => g (Z τ)) (Set.Icc (-|t|) 0) :=
      hcontZ.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
    have hd' : ∀ x ∈ Set.Ioo (-|t|) (0 : ℝ), HasDerivAt (fun τ => g (Z τ)) (hh (Z x)) x := by
      intro x hx
      exact hderiv x (by rw [abs_lt]; exact ⟨hx.1, by linarith [hx.2]⟩)
    obtain ⟨c, hc, hceq⟩ :=
      exists_hasDerivAt_eq_slope (fun τ => g (Z τ)) (fun τ => hh (Z τ))
        (by linarith : -|t| < 0) hcont' hd'
    have hne : (|t| : ℝ) ≠ 0 := ne_of_gt hpos
    have hden : (0 : ℝ) - (-|t|) = |t| := by ring
    rw [hZ0, hden] at hceq
    refine ⟨-c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, ?_⟩
    have hmul : |t| * hh (Z c) = g y - g (Z (-|t|)) := by
      rw [hceq]; field_simp
    rw [neg_neg]
    linarith [hmul]
  have hmain : |g y - (1 / 2) * g (Z (-|t|)) - (1 / 2) * g (Z |t|)| ≤ |t| ^ q := by
    by_cases ha0 : |t| = 0
    · have hza : Z |t| = y := by rw [ha0]; simpa using hZ0
      have hzb : Z (-|t|) = y := by rw [ha0]; simpa using hZ0
      rw [hza, hzb]
      have hzero : g y - (1 / 2) * g y - (1 / 2) * g y = 0 := by ring
      rw [hzero, abs_zero]
      positivity
    · have hapos : 0 < |t| := lt_of_le_of_ne (abs_nonneg t) (Ne.symm ha0)
      obtain ⟨ξ, hξ, hξeq⟩ := hMVT_pos hapos
      obtain ⟨η, hη, hηeq⟩ := hMVT_neg hapos
      have hmid_abs : |(ξ - η) / 2| ≤ |t| := by
        have h1 : |(ξ - η) / 2| = |ξ - η| / 2 := by rw [abs_div]; norm_num
        have h2 : |ξ - η| < |t| := by
          rw [abs_lt]
          constructor <;> linarith [hξ.1, hξ.2, hη.1, hη.2]
        rw [h1]; linarith
      have hstep_le : |(ξ + η) / 2| ≤ 1 := by
        have h1 : (0 : ℝ) < (ξ + η) / 2 := by linarith [hξ.1, hη.1]
        have h2 : (ξ + η) / 2 < |t| := by linarith [hξ.2, hη.2]
        rw [abs_of_pos h1]; linarith
      have hstep1 : |hh (Z ξ) - hh (Z ((ξ - η) / 2))| ≤ ((ξ + η) / 2) ^ (q - 1) := by
        have hru : (ξ - η) / 2 + (ξ + η) / 2 = ξ := by ring
        have hpos : (0 : ℝ) < (ξ + η) / 2 := by linarith [hξ.1, hη.1]
        have hξabs : |ξ| ≤ |t| := by rw [abs_of_pos hξ.1]; linarith [hξ.2]
        have key := hinc ((ξ - η) / 2) ((ξ + η) / 2) hstep_le hmid_abs (by rw [hru]; exact hξabs)
        rw [hru, abs_of_pos hpos] at key
        exact key
      have hstep2 : |hh (Z ((ξ - η) / 2)) - hh (Z (-η))| ≤ ((ξ + η) / 2) ^ (q - 1) := by
        have hru : -η + (ξ + η) / 2 = (ξ - η) / 2 := by ring
        have hpos : (0 : ℝ) < (ξ + η) / 2 := by linarith [hξ.1, hη.1]
        have hηabs : |(-η)| ≤ |t| := by rw [abs_neg, abs_of_pos hη.1]; linarith [hη.2]
        have key := hinc (-η) ((ξ + η) / 2) hstep_le hηabs (by rw [hru]; exact hmid_abs)
        rw [hru, abs_of_pos hpos] at key
        exact key
      have htri : |hh (Z ξ) - hh (Z (-η))| ≤ 2 * ((ξ + η) / 2) ^ (q - 1) := by
        have hsplit : hh (Z ξ) - hh (Z (-η)) =
            (hh (Z ξ) - hh (Z ((ξ - η) / 2))) + (hh (Z ((ξ - η) / 2)) - hh (Z (-η))) := by
          ring
        calc |hh (Z ξ) - hh (Z (-η))|
            = |(hh (Z ξ) - hh (Z ((ξ - η) / 2))) + (hh (Z ((ξ - η) / 2)) - hh (Z (-η)))| := by
              rw [hsplit]
          _ ≤ |hh (Z ξ) - hh (Z ((ξ - η) / 2))| + |hh (Z ((ξ - η) / 2)) - hh (Z (-η))| := abs_add_le _ _
          _ ≤ ((ξ + η) / 2) ^ (q - 1) + ((ξ + η) / 2) ^ (q - 1) := by linarith [hstep1, hstep2]
          _ = 2 * ((ξ + η) / 2) ^ (q - 1) := by ring
      have hΔ : g y - (1 / 2) * g (Z (-|t|)) - (1 / 2) * g (Z |t|) =
          (1 / 2) * |t| * hh (Z (-η)) - (1 / 2) * |t| * hh (Z ξ) := by
        have h1 : g (Z |t|) = g y + |t| * hh (Z ξ) := by linarith [hξeq]
        have h2 : g (Z (-|t|)) = g y - |t| * hh (Z (-η)) := by linarith [hηeq]
        rw [h1, h2]; ring
      rw [hΔ]
      have hfac : (1 / 2) * |t| * hh (Z (-η)) - (1 / 2) * |t| * hh (Z ξ)
          = -(((1 / 2) * |t|) * (hh (Z ξ) - hh (Z (-η)))) := by ring
      rw [hfac, abs_neg, abs_mul]
      have habs : |((1 / 2 : ℝ) * |t|)| = (1 / 2) * |t| := by
        rw [abs_of_nonneg (by positivity)]
      rw [habs]
      have hhalf_lt : (ξ + η) / 2 < |t| := by linarith [hξ.2, hη.2]
      have hhalf_nonneg : (0 : ℝ) ≤ (ξ + η) / 2 := by linarith [hξ.1, hη.1]
      have hrpow : ((ξ + η) / 2) ^ (q - 1) ≤ |t| ^ (q - 1) :=
        Real.rpow_le_rpow hhalf_nonneg (le_of_lt hhalf_lt) (by linarith : (0 : ℝ) ≤ q - 1)
      calc (1 / 2) * |t| * |hh (Z ξ) - hh (Z (-η))|
          ≤ (1 / 2) * |t| * (2 * ((ξ + η) / 2) ^ (q - 1)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = |t| * ((ξ + η) / 2) ^ (q - 1) := by ring
        _ ≤ |t| * |t| ^ (q - 1) := mul_le_mul_of_nonneg_left hrpow (le_of_lt hapos)
        _ = |t| ^ q := by
            have hstepr : |t| ^ (1 + (q - 1)) = |t| * |t| ^ (q - 1) := by
              rw [Real.rpow_add hapos, Real.rpow_one]
            rw [← hstepr, show (1 : ℝ) + (q - 1) = q by ring]
  rw [hYneg, hYpos]
  by_cases ht0 : (0 : ℝ) ≤ t
  · rw [show t = |t| from (abs_of_nonneg ht0).symm]
    simpa using hmain
  · have hneg : t < 0 := not_le.mp ht0
    rw [show t = -|t| from by rw [abs_of_neg hneg]; ring]
    rw [neg_neg]
    rw [show g y - (1 / 2) * g (Z |t|) - (1 / 2) * g (Z (-|t|)) =
        g y - (1 / 2) * g (Z (-|t|)) - (1 / 2) * g (Z |t|) from by ring]
    simpa using hmain
  /- @proof-region region.target-node.session.49b23680da8d0d6c end -/

end
end Statlib.Imported

