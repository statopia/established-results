import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1808818829_8ca719a9_2e15e50c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_360742761_504aff26_057ce99b

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_1880288378_20415929 : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (kappa : ℝ) (hkappa : 0 < kappa),
    ∃ C : ℝ, 0 < C ∧
      ((∀ (J : ℕ), 1 ≤ J → ∀ (f : (Fin d → ℝ) → ℝ),
          (ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
            (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) ≤ smoothOrder s →
              ∀ x ∈ unitCube d, |mixedPartial d w f x| ≤ 1) ∧
            (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = smoothOrder s →
              ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
                |mixedPartial d w f x - mixedPartial d w f y| ≤
                  (1 : ℝ) * Real.rpow (euclidNorm (x - y))
                    (s - (smoothOrder s : ℝ)))) →
          Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) //
              p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} =>
            dEnvelope d p.1.1 p.1.2 f)) ∧
        (∀ (J : ℕ), 1 ≤ J → ∀ (f : (Fin d → ℝ) → ℝ),
          (ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
            (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) ≤ smoothOrder s →
              ∀ x ∈ unitCube d, |mixedPartial d w f x| ≤ 1) ∧
            (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = smoothOrder s →
              ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
                |mixedPartial d w f x - mixedPartial d w f y| ≤
                  (1 : ℝ) * Real.rpow (euclidNorm (x - y))
                    (s - (smoothOrder s : ℝ)))) →
          (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) //
              p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
            dEnvelope d p.1.1 p.1.2 f) ≤ C)) ∧
      ((∀ (J : ℕ), 1 ≤ J → ∀ (f : (Fin d → ℝ) → ℝ),
          (ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
            (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) ≤ smoothOrder s →
              ∀ x ∈ unitCube d, |mixedPartial d w f x| ≤ 1) ∧
            (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = smoothOrder s →
              ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
                |mixedPartial d w f x - mixedPartial d w f y| ≤
                  (1 : ℝ) * Real.rpow (euclidNorm (x - y))
                    (s - (smoothOrder s : ℝ)))) →
          Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) //
              p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} =>
            cLambda d p.1.1 p.1.2 kappa)) ∧
        (∀ (J : ℕ), 1 ≤ J → ∀ (f : (Fin d → ℝ) → ℝ),
          (ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
            (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) ≤ smoothOrder s →
              ∀ x ∈ unitCube d, |mixedPartial d w f x| ≤ 1) ∧
            (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = smoothOrder s →
              ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
                |mixedPartial d w f x - mixedPartial d w f y| ≤
                  (1 : ℝ) * Real.rpow (euclidNorm (x - y))
                    (s - (smoothOrder s : ℝ)))) →
          (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) //
              p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
            cLambda d p.1.1 p.1.2 kappa) ≤ C)) := by
  /- @proof-region region.target-node.session.cbc1cac000044443 begin -/
  intro d hd s hs κ hκ
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have h : 0 < d := by omega
    exact_mod_cast h
  have hζpos : 0 < zetaExp d s := by
    unfold zetaExp
    apply mul_pos (by norm_num)
    apply lt_min (by norm_num)
    apply div_pos _ hdpos
    linarith
  set η : ℝ := 1 / 2 + zetaExp d s with hηdef
  have hηpos : 0 < η := by rw [hηdef]; linarith
  set γ : ℝ := min η κ with hγdef
  have hγpos : 0 < γ := by rw [hγdef]; exact lt_min hηpos hκ
  have hηγ : γ ≤ η := by rw [hγdef]; exact min_le_left _ _
  have hκγ : γ ≤ κ := by rw [hγdef]; exact min_le_right _ _
  set a : ℝ := Real.rpow 2 (-γ) with hadef
  have hapos : 0 < a := by rw [hadef]; exact Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : a < 1 := by
    rw [hadef]
    have h2g : (1:ℝ) < (2:ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγpos
    have heq : Real.rpow 2 (-γ) = ((2:ℝ) ^ γ)⁻¹ := by
      rw [show Real.rpow 2 (-γ) = (2:ℝ) ^ (-γ) from rfl]
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [heq]
    exact inv_lt_one_of_one_lt₀ h2g
  set S : ℝ := (1 - a)⁻¹ with hSdef
  have hSsum : (∑' n : ℕ, a ^ n) = S := by
    rw [hSdef]
    exact tsum_geometric_of_lt_one hapos.le ha1
  have hSnonneg : 0 ≤ S := by
    rw [hSdef]
    exact (inv_pos.mpr (by linarith : (0:ℝ) < 1 - a)).le
  obtain ⟨B, hBpos, hgeo, hbgeo⟩ := statopia_math_node_1808818829_8ca719a9 d hd γ hγpos
  have hSp : ∀ l : ℕ, 0 < hScale l := by
    intro l; unfold hScale; positivity
  have hSle : ∀ l : ℕ, hScale l ≤ 1 := by
    intro l; unfold hScale
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hζle : zetaExp d s ≤ 1 / 4 := by
    unfold zetaExp
    have h : min (1/2:ℝ) ((s - (d:ℝ)/2 - 1)/(d:ℝ)) ≤ 1/2 := min_le_left _ _
    nlinarith [h]
  have hγ2 : γ ≤ 2 := by
    rw [hγdef]
    have hη2 : η ≤ 2 := by rw [hηdef]; linarith [hζle]
    linarith [min_le_left η κ]
  have h2dpos : (0:ℝ) < (2:ℝ)^d := by positivity
  have hCpos : (0:ℝ) < (2:ℝ)^d * B + 1 := by linarith [mul_pos h2dpos hBpos]
  have hcl_le : ∀ p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
      cLambda d p.1.1 p.1.2 κ ≤ ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) γ := by
    intro p
    unfold cLambda
    exact Finset.prod_le_prod (fun k _ => (Real.rpow_pos_of_pos (hSp (p.1.2 k)) κ).le)
      (fun k _ => (Real.antitone_rpow_of_base_le_one (hSp (p.1.2 k)) (hSle (p.1.2 k))) hκγ)
  have hcl_nonneg : ∀ p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
      0 ≤ cLambda d p.1.1 p.1.2 κ := by
    intro p; unfold cLambda
    exact Finset.prod_nonneg (fun k _ => (Real.rpow_pos_of_pos (hSp (p.1.2 k)) κ).le)
  have hγη : γ ≤ 1 / 2 + zetaExp d s := by rw [hηdef] at hηγ; exact hηγ
  have hγ3 : γ ≤ 3 / 2 + zetaExp d s := by linarith
  have henv_le : ∀ (f : (Fin d → ℝ) → ℝ),
      (ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
      (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) ≤ smoothOrder s →
        ∀ x ∈ unitCube d, |mixedPartial d w f x| ≤ 1) ∧
      (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = smoothOrder s →
        ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
          |mixedPartial d w f x - mixedPartial d w f y| ≤
            (1 : ℝ) * Real.rpow (euclidNorm (x - y)) (s - (smoothOrder s : ℝ)))) →
      ∀ p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0},
        dEnvelope d p.1.1 p.1.2 f ≤ (2:ℝ)^d * ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) γ := by
    intro f hf p
    obtain ⟨hA, _hsupp⟩ := p.2
    obtain ⟨hcard1, hcard2⟩ := statopia_math_node_360742761_504aff26 d hd s hs f hf p.1.1 p.1.2 hA
    have hAcard : 0 < p.1.1.card := Finset.Nonempty.card_pos hA
    rcases (show p.1.1.card = 1 ∨ 2 ≤ p.1.1.card by omega) with hc | hc
    · obtain ⟨k0, hk⟩ := Finset.card_eq_one.mp hc
      have hb : dEnvelope d p.1.1 p.1.2 f ≤ 2 * (hScale (p.1.2 k0))^2 :=
        hcard1 hc k0 (by rw [hk]; exact Finset.mem_singleton_self k0)
      have hprod_eq : (∏ u ∈ p.1.1, Real.rpow (hScale (p.1.2 u)) γ) = Real.rpow (hScale (p.1.2 k0)) γ := by
        rw [hk]; simp
      rw [hprod_eq]
      have hpow : (hScale (p.1.2 k0))^2 ≤ Real.rpow (hScale (p.1.2 k0)) γ := by
        rw [← Real.rpow_natCast]
        exact (Real.antitone_rpow_of_base_le_one (hSp (p.1.2 k0)) (hSle (p.1.2 k0))) hγ2
      have h2d : (2:ℝ) ≤ (2:ℝ)^d := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ d)
      calc dEnvelope d p.1.1 p.1.2 f ≤ 2 * (hScale (p.1.2 k0))^2 := hb
        _ ≤ 2 * Real.rpow (hScale (p.1.2 k0)) γ := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ ≤ (2:ℝ)^d * Real.rpow (hScale (p.1.2 k0)) γ :=
            mul_le_mul_of_nonneg_right h2d (Real.rpow_pos_of_pos (hSp (p.1.2 k0)) γ).le
    · obtain ⟨q, hq⟩ := hA
      have hb : dEnvelope d p.1.1 p.1.2 f ≤
          (2:ℝ)^p.1.1.card * Real.rpow (hScale (p.1.2 q)) (3 / 2 + zetaExp d s) *
            ∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) (1 / 2 + zetaExp d s) :=
        hcard2 hc q hq
      have hcd : p.1.1.card ≤ d := by
        have h := Finset.card_le_card (Finset.subset_univ p.1.1)
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact h
      have h2card : (2:ℝ)^p.1.1.card ≤ (2:ℝ)^d :=
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcd
      have hrq : Real.rpow (hScale (p.1.2 q)) (3 / 2 + zetaExp d s) ≤ Real.rpow (hScale (p.1.2 q)) γ :=
        (Real.antitone_rpow_of_base_le_one (hSp (p.1.2 q)) (hSle (p.1.2 q))) hγ3
      have hPe : (∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) (1 / 2 + zetaExp d s)) ≤
          ∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) γ := by
        apply Finset.prod_le_prod (fun u _ => (Real.rpow_pos_of_pos (hSp (p.1.2 u)) _).le)
        intro u _
        exact (Real.antitone_rpow_of_base_le_one (hSp (p.1.2 u)) (hSle (p.1.2 u))) hγη
      have hPa_nonneg : (0:ℝ) ≤ ∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) (1 / 2 + zetaExp d s) :=
        Finset.prod_nonneg (fun u _ => (Real.rpow_pos_of_pos (hSp (p.1.2 u)) _).le)
      rw [← Finset.mul_prod_erase p.1.1 (fun u => Real.rpow (hScale (p.1.2 u)) γ) hq]
      calc dEnvelope d p.1.1 p.1.2 f
          ≤ (2:ℝ)^p.1.1.card * Real.rpow (hScale (p.1.2 q)) (3 / 2 + zetaExp d s) *
              ∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) (1 / 2 + zetaExp d s) := hb
        _ ≤ (2:ℝ)^d * Real.rpow (hScale (p.1.2 q)) (3 / 2 + zetaExp d s) *
              ∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) (1 / 2 + zetaExp d s) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2card (Real.rpow_pos_of_pos (hSp (p.1.2 q)) _).le) hPa_nonneg
        _ ≤ (2:ℝ)^d * Real.rpow (hScale (p.1.2 q)) γ *
              ∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) (1 / 2 + zetaExp d s) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrq (by positivity)) hPa_nonneg
        _ ≤ (2:ℝ)^d * Real.rpow (hScale (p.1.2 q)) γ *
              ∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) γ := by
            exact mul_le_mul_of_nonneg_left hPe
              (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (hSp (p.1.2 q)) γ).le)
        _ = (2:ℝ)^d * (Real.rpow (hScale (p.1.2 q)) γ *
              ∏ u ∈ p.1.1.erase q, Real.rpow (hScale (p.1.2 u)) γ) := by rw [mul_assoc]
  have hdenv_nonneg : ∀ (f : (Fin d → ℝ) → ℝ) (p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0}),
      0 ≤ dEnvelope d p.1.1 p.1.2 f := by
    intro f p
    unfold dEnvelope
    have hfin : (Set.Finite {r : ℝ | ∃ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d p.1.1 p.1.2 k)), r = |mixedCenterDiff d p.1.1 p.1.2 f (epsVal eps) (fun k => (a k).val)|}) := by
      apply Set.Finite.subset (Set.finite_range (fun (pp : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin (2 ^ levEff d p.1.1 p.1.2 k))) => |mixedCenterDiff d p.1.1 p.1.2 f (epsVal pp.1) (fun k => (pp.2 k).val)|))
      rintro r ⟨eps, a, rfl⟩
      exact ⟨(eps, a), rfl⟩
    let e0 : (k : Fin d) → Fin 2 := fun _ => ⟨0, by norm_num⟩
    let a0 : (k : Fin d) → Fin (2 ^ levEff d p.1.1 p.1.2 k) := fun k => ⟨0, pow_pos (by norm_num : (0:ℕ) < 2) (levEff d p.1.1 p.1.2 k)⟩
    have hmem : |mixedCenterDiff d p.1.1 p.1.2 f (epsVal e0) (fun k => (a0 k).val)| ∈ {r : ℝ | ∃ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d p.1.1 p.1.2 k)), r = |mixedCenterDiff d p.1.1 p.1.2 f (epsVal eps) (fun k => (a k).val)|} :=
      ⟨e0, a0, rfl⟩
    exact le_trans (abs_nonneg _) (le_csSup hfin.bddAbove hmem)
  refine ⟨(2:ℝ)^d * B + 1, hCpos, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro J hJ f hf
    have hgs : Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} => (2:ℝ)^d * ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) γ) :=
      hgeo.mul_left ((2:ℝ)^d)
    exact Summable.of_nonneg_of_le (fun p => hdenv_nonneg f p) (fun p => henv_le f hf p) hgs
  · intro J hJ f hf
    have hgs : Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} => (2:ℝ)^d * ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) γ) :=
      hgeo.mul_left ((2:ℝ)^d)
    have hds : Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} => dEnvelope d p.1.1 p.1.2 f) :=
      Summable.of_nonneg_of_le (fun p => hdenv_nonneg f p) (fun p => henv_le f hf p) hgs
    calc (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0}, dEnvelope d p.1.1 p.1.2 f)
        ≤ (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0}, (2:ℝ)^d * ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) γ) :=
          hds.tsum_le_tsum (fun p => henv_le f hf p) hgs
      _ = (2:ℝ)^d * (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0}, ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) γ) := by
          rw [tsum_mul_left]
      _ ≤ (2:ℝ)^d * B := mul_le_mul_of_nonneg_left hbgeo h2dpos.le
      _ ≤ (2:ℝ)^d * B + 1 := by linarith [mul_pos h2dpos hBpos]
  · intro J hJ f hf
    exact Summable.of_nonneg_of_le hcl_nonneg (fun p => hcl_le p) hgeo
  · intro J hJ f hf
    have hcs : Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0} => cLambda d p.1.1 p.1.2 κ) :=
      Summable.of_nonneg_of_le hcl_nonneg (fun p => hcl_le p) hgeo
    calc (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0}, cLambda d p.1.1 p.1.2 κ)
        ≤ (∑' p : {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀ k : Fin d, k ∉ p.1 → p.2 k = 0}, ∏ k ∈ p.1.1, Real.rpow (hScale (p.1.2 k)) γ) :=
          hcs.tsum_le_tsum (fun p => hcl_le p) hgeo
      _ ≤ B := hbgeo
      _ ≤ (2:ℝ)^d * B + 1 := by
          have h1 : (1:ℝ) ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
          have hBle : B ≤ (2:ℝ)^d * B := by
            calc B = 1 * B := (one_mul B).symm
              _ ≤ (2:ℝ)^d * B := mul_le_mul_of_nonneg_right h1 hBpos.le
          linarith
  /- @proof-region region.target-node.session.cbc1cac000044443 end -/

end

end Statlib.Imported

