import Lean
import ProverJobs.job_48af25df_8e9b_4351_a1f7_effc529831bf.Vocabulary
import ProverJobs.job_48af25df_8e9b_4351_a1f7_effc529831bf.Base

namespace PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScore314 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScore314))
open _root_.PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf.Statlib.Imported.DecorrelatedScore314
open DecorrelatedScore314

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScore314 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScore314))
open _root_.PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf.Statlib.Imported.DecorrelatedScore314

set_option autoImplicit false in
theorem partial_information_envelope_3eba11d0 : ∀ {A : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (A n)]
    (p s : ℕ → ℕ)
    (models : (n : ℕ) → Model n (p n) (A n))
    (G : (n : ℕ) → (models n).Null (s n) → Set (Fin n → A n))
    (a d : ℕ → ℝ≥0) (K2 K5 : ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0))
    (hK2 : 0 ≤ K2) (hK5 : 0 ≤ K5)
    (hInfoCompatibility : ∀ᶠ n : ℕ in atTop,
      ∀ b : (models n).Null (s n), (models n).InformationCompatible b.val)
    (hGood : ∀ᶠ n : ℕ in atTop,
      ∀ (b : (models n).Null (s n)) (x : Fin n → A n), x ∈ G n b →
        x ∈ (models n).F2 b.val (K2 * (a n : ℝ)) ∧
        x ∈ (models n).F5 b.val (K5 * (d n : ℝ)) ∧
        (models n).MixedBlocksTransposeAt x ((models n).betaHat x))
    (hRateW : UniformLittleO models s (fun n b => l1 ((models n).wStar b) * (d n : ℝ)))
    (hRateInfo : UniformLittleO models s (fun n b => (a n : ℝ) *
      maxAbs (fun j : Fin (p n) => (models n).info b none (some j)))),
    ∃ r : ℕ → ℝ≥0, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (b : (models n).Null (s n)) (x : Fin n → A n), x ∈ G n b →
          |(models n).infoHat x - (models n).partialInfo b.val| ≤ (r n : ℝ) := by
  /- @proof-region region.target-node.session.852e99c28fa0bd86 begin -/
  classical
  intro A inst p s models G a d K2 K5 ha hd hK2 hK5 hInfoCompatibility hGood hRateW hRateInfo
  have hentry {J : Type} [Fintype J] (f : J → ℝ) (j : J) : |f j| ≤ maxAbs f := by
    exact_mod_cast (Finset.le_sup (f := fun i : J => (⟨|f i|, abs_nonneg _⟩ : ℝ≥0))
      (Finset.mem_univ j))
  have hdot {q : ℕ} (u z : Nuisance q) (C : ℝ) (hz : ∀ j, |z j| ≤ C) :
      |∑ j, u j * z j| ≤ l1 u * C := by
    calc
      |∑ j, u j * z j| ≤ ∑ j, |u j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |u j| * C := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = l1 u * C := (Finset.sum_mul _ _ _).symm
  have hpoint : ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n), ∀ x ∈ G n b,
      |(models n).infoHat x - (models n).partialInfo b.val| ≤
        K5 * (d n : ℝ) + K5 * (l1 ((models n).wStar b.val) * (d n : ℝ)) +
        K2 * ((a n : ℝ) * maxAbs (fun j : Fin (p n) => (models n).info b.val none (some j))) +
        K2 * K5 * (a n : ℝ) * (d n : ℝ) := by
    filter_upwards [hInfoCompatibility, hGood] with n hc hg
    intro b x hx
    obtain ⟨hw, hh, hs⟩ := hg b x hx
    let H := (models n).hess x ((models n).betaHat x)
    let I := (models n).info b.val
    let w := (models n).wStar b.val
    let v := (models n).wHat x
    let C := K5 * (d n : ℝ)
    let L := maxAbs (fun j : Fin (p n) => I none (some j))
    change l1 (v - w) ≤ K2 * (a n : ℝ) at hw
    change maxAbs (fun ij : Coordinate (p n) × Coordinate (p n) =>
      H ij.1 ij.2 - I ij.1 ij.2) ≤ C at hh
    have hH (i j : Coordinate (p n)) : |H i j - I i j| ≤ C :=
      (hentry (fun ij : Coordinate (p n) × Coordinate (p n) =>
        H ij.1 ij.2 - I ij.1 ij.2) (i, j)).trans hh
    have hcol (j : Fin (p n)) : |H (some j) none| ≤ L + C := by
      have hsym : H none (some j) = H (some j) none := hs j
      rw [← hsym]
      calc
        |H none (some j)| ≤ |H none (some j) - I none (some j)| + |I none (some j)| := by
          simpa only [sub_zero] using abs_sub_le (H none (some j)) (I none (some j)) 0
        _ ≤ C + L := add_le_add (hH none (some j)) (hentry (fun k => I none (some k)) j)
        _ = L + C := by ring
    have hsum₁ := hdot w (fun j => H (some j) none - I (some j) none) C
      (fun j => hH (some j) none)
    have hsum₂ := hdot (v - w) (fun j => H (some j) none) (L + C) hcol
    have hLC : 0 ≤ L + C := by
      have hL : 0 ≤ L := NNReal.coe_nonneg _
      exact add_nonneg hL (mul_nonneg hK5 (NNReal.coe_nonneg _))
    have hsplit : (∑ j, v j * H (some j) none) - (∑ j, w j * I (some j) none) =
        (∑ j, w j * (H (some j) none - I (some j) none)) +
        (∑ j, (v - w) j * H (some j) none) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change v j * H (some j) none - w j * I (some j) none =
        w j * (H (some j) none - I (some j) none) + (v j - w j) * H (some j) none
      ring
    have hmain : (models n).infoHat x - (models n).partialInfo b.val =
        H none none - I none none -
          ((∑ j, w j * (H (some j) none - I (some j) none)) +
            (∑ j, (v - w) j * H (some j) none)) := by
      rw [(hc b).2, ← hsplit]
      change (H none none - ∑ j, v j * H (some j) none) -
        (I none none - ∑ j, w j * I (some j) none) = _
      ring
    rw [hmain]
    let S := ∑ j, w j * (H (some j) none - I (some j) none)
    let T := ∑ j, (v - w) j * H (some j) none
    calc
      |H none none - I none none - (S + T)| ≤ |H none none - I none none| + |S + T| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (H none none - I none none) 0 (S + T)
      _ ≤ C + (|S| + |T|) := by
        apply add_le_add (hH none none)
        exact abs_add_le S T
      _ ≤ C + (l1 w * C + (K2 * (a n : ℝ)) * (L + C)) :=
        add_le_add_right (add_le_add hsum₁ (hsum₂.trans (mul_le_mul_of_nonneg_right hw hLC))) C
      _ = _ := by
        change C + (l1 w * C + K2 * (a n : ℝ) * (L + C)) =
          K5 * (d n : ℝ) + K5 * (l1 w * (d n : ℝ)) +
            K2 * ((a n : ℝ) * L) + K2 * K5 * (a n : ℝ) * (d n : ℝ)
        dsimp only [C]
        ring
  have haR : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using (NNReal.tendsto_coe.mpr ha)
  have hdR : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using (NNReal.tendsto_coe.mpr hd)
  have hscalar₁ : Tendsto (fun n => K5 * (d n : ℝ)) atTop (𝓝 0) := by
    simpa using hdR.const_mul K5
  have hscalar₂ : Tendsto (fun n => K2 * K5 * (a n : ℝ) * (d n : ℝ)) atTop (𝓝 0) := by
    simpa using (haR.const_mul (K2 * K5)).mul hdR
  have hscaled (u : (n : ℕ) → Param (p n) → ℝ) (hu : UniformLittleO models s u)
      (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n), K * u n b.val ≤ ε := by
    rcases eq_or_lt_of_le hK with rfl | hk
    · exact Filter.Eventually.of_forall (fun n b => by simpa using hε.le)
    · filter_upwards [hu (ε / K) (div_pos hε hk)] with n hn
      intro b
      calc
        K * u n b.val ≤ K * |u n b.val| := mul_le_mul_of_nonneg_left (le_abs_self _) hK
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left (hn b) hK
        _ = ε := by field_simp
  have htol (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ∀ b : (models n).Null (s n), ∀ x ∈ G n b,
        |(models n).infoHat x - (models n).partialInfo b.val| ≤ ε := by
    have he : 0 < ε / 4 := by positivity
    have h₁ := Metric.tendsto_nhds.mp hscalar₁ (ε / 4) he
    have h₂ := Metric.tendsto_nhds.mp hscalar₂ (ε / 4) he
    filter_upwards [hpoint, h₁, h₂, hscaled _ hRateW K5 hK5 _ he,
      hscaled _ hRateInfo K2 hK2 _ he] with n hn hn₁ hn₂ hn₃ hn₄
    intro b x hx
    simp only [Real.dist_eq, sub_zero] at hn₁ hn₂
    have hh₁ := (le_abs_self _).trans hn₁.le
    have hh₂ := (le_abs_self _).trans hn₂.le
    have hh₃ := hn₃ b
    have hh₄ := hn₄ b
    have hh := hn b x hx
    linarith only [hh₁, hh₂, hh₃, hh₄, hh]
  let S (n : ℕ) : Set ℝ≥0 := {t | t = 0 ∨ ∃ (b : (models n).Null (s n)) (x : Fin n → A n),
      x ∈ G n b ∧ (t : ℝ) = |(models n).infoHat x - (models n).partialInfo b.val|}
  let r (n : ℕ) : ℝ≥0 := if BddAbove (S n) then sSup (S n) else 0
  have hS (n : ℕ) : (S n).Nonempty := ⟨0, Or.inl rfl⟩
  have hupper (n : ℕ) (t : ℝ≥0)
      (hn : ∀ b : (models n).Null (s n), ∀ x ∈ G n b,
        |(models n).infoHat x - (models n).partialInfo b.val| ≤ (t : ℝ)) :
      ∀ u ∈ S n, u ≤ t := by
    intro u hu
    rcases hu with h | ⟨b, x, hx, h⟩
    · rw [h]
      exact zero_le _
    · exact NNReal.coe_le_coe.mp (h.trans_le (hn b x hx))
  refine ⟨r, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he : 0 < ε / 2 := by positivity
    let t : ℝ≥0 := ⟨ε / 2, he.le⟩
    filter_upwards [htol (ε / 2) he] with n hn
    have hu := hupper n t hn
    have hb : BddAbove (S n) := ⟨t, hu⟩
    have hr : r n ≤ t := by
      simpa only [r, if_pos hb] using (csSup_le (hS n) hu)
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact (NNReal.coe_le_coe.mpr hr).trans_lt (show ε / 2 < ε by linarith)
  · filter_upwards [htol 1 (by norm_num)] with n hn
    intro b x hx
    have hb : BddAbove (S n) := ⟨1, hupper n 1 (by exact_mod_cast hn)⟩
    let e : ℝ≥0 := ⟨|(models n).infoHat x - (models n).partialInfo b.val|, abs_nonneg _⟩
    have he : e ∈ S n := Or.inr ⟨b, x, hx, rfl⟩
    have hle : e ≤ r n := by
      simpa only [r, if_pos hb] using (le_csSup hb he)
    exact NNReal.coe_le_coe.mpr hle
  /- @proof-region region.target-node.session.852e99c28fa0bd86 end -/

end

end Statlib.Imported

