import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_614886114_352f1d3e : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    (𝓕 : FunctionClass 𝒳) (h𝓕 : IsMeasurableClass 𝓕)
    (f0 : 𝒳 → ℝ) (hf0 : Measurable f0)
    (b1 : ℝ) (hb1_pos : 0 < b1) (hb1_f0 : ∀ x, |f0 x| ≤ b1)
    (hb1_class : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳)
    (hX_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => X ω p.1 p.2))
    (β : ℝ) (hβ : 0 ≤ β)
    (u : Fin n → 𝒳 → ℝ) (hu : ∀ i, Measurable (u i))
    (ρ : ℝ)
    (s : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
    (∀ ω : Ωp,
      (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then
              s.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) *
                      (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                      (f.1 (X ω i j) - f0 (X ω i j))|)
            else 0) ≤
        2 * β * localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s) ∧
      (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then
              s.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) *
                      (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                      (f.1 (X ω i j) - f0 (X ω i j))|)
            else 0)) ∂μ) ≤
        2 * β * (∫ ω, localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s ∂μ) := by
  /- @proof-region region.target-node.session.f9bf071a43aebff7 begin -/
  intro 𝒳 _ Px hPx 𝓕 h𝓕 f0 hf0 b1 hb1_pos hb1_f0 hb1_class n m hn hm Ωp _ μ hμ X hX_meas β hβ
    u hu ρ s
  have hpt : ∀ ω : Ωp,
      (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then
              s.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                  ∑ i : Fin n, ∑ j : Fin m,
                    repeatedMeasuresRademacherSign (σ i j) *
                      (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                      (f.1 (X ω i j) - f0 (X ω i j))|)
            else 0) ≤
        2 * β * localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s := by
    intro ω
    classical
    let K : ℝ := ((n : ℝ) * (m : ℝ))⁻¹
    let psi : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → Fin n × Fin m → ℝ :=
      fun f p => f.1 (X ω p.1 p.2) - f0 (X ω p.1 p.2)
    let eps : (Fin n → Fin m → Bool) → Fin n × Fin m → ℝ :=
      fun σ p => repeatedMeasuresRademacherSign (σ p.1 p.2)
    let T : (Fin n → Fin m → Bool) → (Fin n × Fin m → ℝ) → ℝ :=
      fun σ c => if h : s.Nonempty then
          s.sup' h (fun f => |K * ∑ i : Fin n, ∑ j : Fin m, eps σ (i, j) * c (i, j) * psi f (i, j)|)
        else 0
    let A : (Fin n × Fin m → ℝ) → ℝ :=
      fun c => (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, T σ c
    let A1 : ℝ :=
      (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool, if h : s.Nonempty then
          s.sup' h (fun f => |K * ∑ i : Fin n, ∑ j : Fin m, eps σ (i, j) * psi f (i, j)|)
        else 0
    have hWb : ∀ p : Fin n × Fin m,
        |SignType.sign (u p.1 (X ω p.1 p.2)) * min |u p.1 (X ω p.1 p.2)| β| ≤ β := by
      intro p
      have h1 : |(SignType.sign (u p.1 (X ω p.1 p.2)) : ℝ)| ≤ 1 := by
        rcases h : SignType.sign (u p.1 (X ω p.1 p.2)) with _ | _ | _ <;>
          (first | norm_num | simp | decide)
      have h2 : |min |u p.1 (X ω p.1 p.2)| β| ≤ β := by
        rw [abs_of_nonneg (le_min (abs_nonneg _) hβ)]
        exact min_le_right _ _
      calc |SignType.sign (u p.1 (X ω p.1 p.2)) * min |u p.1 (X ω p.1 p.2)| β|
          = |(SignType.sign (u p.1 (X ω p.1 p.2)) : ℝ)| *
              |min |u p.1 (X ω p.1 p.2)| β| := abs_mul _ _
        _ ≤ 1 * β := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = β := one_mul β
    have hkey : ∀ c : Fin n × Fin m → ℝ, (∀ p, |c p| ≤ β) → A c ≤ 2 * β * A1 := by
      intro c hc
      by_cases hs : s.Nonempty
      · let S : (Fin n → Fin m → Bool) → (Fin n × Fin m → ℝ) → ℝ :=
          fun σ w => s.sup' hs (fun f => |K * ∑ p : Fin n × Fin m, eps σ p * w p * psi f p|)
        let S1 : (Fin n → Fin m → Bool) → ℝ :=
          fun σ => s.sup' hs (fun f => |K * ∑ p : Fin n × Fin m, eps σ p * psi f p|)
        have hinner : ∀ (σ : Fin n → Fin m → Bool) (w : Fin n × Fin m → ℝ)
            (f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
            (∑ i : Fin n, ∑ j : Fin m, eps σ (i, j) * w (i, j) * psi f (i, j))
              = ∑ p : Fin n × Fin m, eps σ p * w p * psi f p := by
          intro σ w f
          exact (Fintype.sum_prod_type
            (f := fun q : Fin n × Fin m => eps σ q * w q * psi f q)).symm
        have hinner1 : ∀ (σ : Fin n → Fin m → Bool)
            (f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
            (∑ i : Fin n, ∑ j : Fin m, eps σ (i, j) * psi f (i, j))
              = ∑ p : Fin n × Fin m, eps σ p * psi f p := by
          intro σ f
          simpa using hinner σ (fun _ => 1) f
        have sup_congr : ∀ (g g' : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧
            integratedSquaredError Px f f0 ≤ ρ} → ℝ),
            (∀ f, g f = g' f) → s.sup' hs g = s.sup' hs g' := by
          intro g g' hgg
          refine le_antisymm (Finset.sup'_le hs g (fun f hf => ?_))
            (Finset.sup'_le hs g' (fun f hf => ?_))
          · rw [hgg f]; exact Finset.le_sup' g' hf
          · rw [← hgg f]; exact Finset.le_sup' g hf
        have hT : ∀ (σ : Fin n → Fin m → Bool) (w : Fin n × Fin m → ℝ), T σ w = S σ w := by
          intro σ w
          refine (dif_pos hs).trans ?_
          exact sup_congr _ _ (fun f => by rw [hinner])
        have hAc : A c = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, S σ c := by
          simp only [A, hT]
        have hA1 : A1 = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, S1 σ := by
          simp only [A1]
          congr 1
          exact Finset.sum_congr rfl
            (fun σ _ => (dif_pos hs).trans (sup_congr _ _ (fun f => by rw [hinner1])))
        rw [hAc, hA1]
        have hcpos : (0 : ℝ) < (Fintype.card (Fin n → Fin m → Bool) : ℝ) := by
          have h : 0 < Fintype.card (Fin n → Fin m → Bool) := Fintype.card_pos
          exact_mod_cast h
        have hcnonneg : (0 : ℝ) ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ :=
          inv_nonneg.mpr hcpos.le
        have hS1nonneg : ∀ σ : Fin n → Fin m → Bool, 0 ≤ S1 σ := by
          intro σ
          obtain ⟨f₀, hf₀⟩ := hs
          exact le_trans (abs_nonneg _)
            (Finset.le_sup' (fun f => |K * ∑ p : Fin n × Fin m, eps σ p * psi f p|) hf₀)
        have hnonneg : 0 ≤ ∑ σ, S1 σ := Finset.sum_nonneg (fun σ _ => hS1nonneg σ)
        have hpair : ∀ (α γ : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → ℝ)
            (D E : ℝ), |D| ≤ |E| →
            s.sup' hs (fun f => |α f + D * γ f|) + s.sup' hs (fun f => |α f - D * γ f|)
              ≤ s.sup' hs (fun f => |α f + E * γ f|) + s.sup' hs (fun f => |α f - E * γ f|) := by
          have hcore2 : ∀ (α γ : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧
              integratedSquaredError Px f f0 ≤ ρ} → ℝ) (c : ℝ), |c| ≤ 1 →
              s.sup' hs (fun f => |α f + c * γ f|) + s.sup' hs (fun f => |α f - c * γ f|)
                ≤ s.sup' hs (fun f => |α f + γ f|) + s.sup' hs (fun f => |α f - γ f|) := by
            intro α γ c hcabs
            have hcore : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
                s.sup' hs (fun f => |α f + c * γ f|) + s.sup' hs (fun f => |α f - c * γ f|)
                  ≤ s.sup' hs (fun f => |α f + γ f|) + s.sup' hs (fun f => |α f - γ f|) := by
              intro c hc0 hc1
              let U0 : ℝ := s.sup' hs (fun f => |α f|)
              let U1 : ℝ := s.sup' hs (fun f => |α f + γ f|)
              let U2 : ℝ := s.sup' hs (fun f => |α f - γ f|)
              have h0 : 2 * U0 ≤ U1 + U2 := by
                have h0' : U0 ≤ (U1 + U2) / 2 := by
                  refine Finset.sup'_le hs (fun f => |α f|) (fun f hf => ?_)
                  have hB : |α f + γ f| ≤ U1 := Finset.le_sup' (fun f => |α f + γ f|) hf
                  have hC : |α f - γ f| ≤ U2 := Finset.le_sup' (fun f => |α f - γ f|) hf
                  have hkey : 2 * |α f| ≤ |α f + γ f| + |α f - γ f| := by
                    have he : (α f + γ f) + (α f - γ f) = 2 * α f := by ring
                    calc 2 * |α f| = |2 * α f| := by rw [abs_mul]; norm_num
                      _ = |(α f + γ f) + (α f - γ f)| := by rw [he]
                      _ ≤ |α f + γ f| + |α f - γ f| := abs_add_le _ _
                  linarith
                linarith
              have h2 : s.sup' hs (fun f => |α f + c * γ f|) ≤ (1 - c) * U0 + c * U1 := by
                refine Finset.sup'_le hs _ (fun f hf => ?_)
                have hA : |α f| ≤ U0 := Finset.le_sup' (fun f => |α f|) hf
                have hB : |α f + γ f| ≤ U1 := Finset.le_sup' (fun f => |α f + γ f|) hf
                have hd : α f + c * γ f = (1 - c) * α f + c * (α f + γ f) := by ring
                have htri : |α f + c * γ f| ≤ |(1 - c) * α f| + |c * (α f + γ f)| := by
                  rw [hd]; exact abs_add_le _ _
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c),
                  abs_of_nonneg hc0] at htri
                nlinarith [htri, hA, hB]
              have h3 : s.sup' hs (fun f => |α f - c * γ f|) ≤ (1 - c) * U0 + c * U2 := by
                refine Finset.sup'_le hs _ (fun f hf => ?_)
                have hA : |α f| ≤ U0 := Finset.le_sup' (fun f => |α f|) hf
                have hC : |α f - γ f| ≤ U2 := Finset.le_sup' (fun f => |α f - γ f|) hf
                have hd : α f - c * γ f = (1 - c) * α f + c * (α f - γ f) := by ring
                have htri : |α f - c * γ f| ≤ |(1 - c) * α f| + |c * (α f - γ f)| := by
                  rw [hd]; exact abs_add_le _ _
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c),
                  abs_of_nonneg hc0] at htri
                nlinarith [htri, hA, hC]
              have h4 : 2 * ((1 - c) * U0) ≤ (1 - c) * U1 + (1 - c) * U2 := by
                have hc' : 0 ≤ 1 - c := by linarith
                have h5 := mul_le_mul_of_nonneg_left h0 hc'
                calc 2 * ((1 - c) * U0) = (1 - c) * (2 * U0) := by ring
                  _ ≤ (1 - c) * (U1 + U2) := h5
                  _ = (1 - c) * U1 + (1 - c) * U2 := by ring
              linarith [h2, h3, h4]
            rcases lt_trichotomy c 0 with hcneg | hczero | hcpos
            · have hneg : -c = |c| := by rw [abs_of_neg hcneg]
              have hc' : (0 : ℝ) ≤ -c := by linarith
              have hc1' : -c ≤ 1 := by rw [hneg]; exact hcabs
              have e1 : s.sup' hs (fun f => |α f + c * γ f|)
                  = s.sup' hs (fun f => |α f - (-c) * γ f|) :=
                sup_congr _ _ (fun f => by congr 1; ring)
              have e2 : s.sup' hs (fun f => |α f - c * γ f|)
                  = s.sup' hs (fun f => |α f + (-c) * γ f|) :=
                sup_congr _ _ (fun f => by congr 1; ring)
              rw [e1, e2]
              linarith [hcore (-c) hc' hc1']
            · subst hczero
              exact hcore 0 le_rfl (by norm_num)
            · exact hcore c hcpos.le (by rwa [abs_of_pos hcpos] at hcabs)
          intro α γ D E hDE
          rcases eq_or_ne E 0 with hE | hE
          · have hD : D = 0 := by
              have hle : |D| ≤ 0 := by simpa [hE] using hDE
              exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg D))
            rw [hD, hE]
          · have hEpos : 0 < |E| := abs_pos.mpr hE
            set γ' : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → ℝ :=
              fun f => E * γ f with hγ'
            have hc1 : |D / E| ≤ 1 := by
              rw [abs_div, div_le_one hEpos]
              exact hDE
            have hmain := hcore2 α γ' (D / E) hc1
            have e1 : s.sup' hs (fun f => |α f + D / E * γ' f|)
                = s.sup' hs (fun f => |α f + D * γ f|) := by
              refine sup_congr _ _ (fun f => ?_)
              rw [hγ']
              congr 1
              field_simp
            have e2 : s.sup' hs (fun f => |α f - D / E * γ' f|)
                = s.sup' hs (fun f => |α f - D * γ f|) := by
              refine sup_congr _ _ (fun f => ?_)
              rw [hγ']
              congr 1
              field_simp
            have e3 : s.sup' hs (fun f => |α f + γ' f|)
                = s.sup' hs (fun f => |α f + E * γ f|) :=
              sup_congr _ _ (fun f => by rw [hγ'])
            have e4 : s.sup' hs (fun f => |α f - γ' f|)
                = s.sup' hs (fun f => |α f - E * γ f|) :=
              sup_congr _ _ (fun f => by rw [hγ'])
            rw [e1, e2, e3, e4] at hmain
            exact hmain
        have hstep : ∀ (w : Fin n × Fin m → ℝ) (p : Fin n × Fin m), |w p| ≤ β →
            ∑ σ, S σ w ≤ ∑ σ, S σ (fun q => if q = p then β else w q) := by
          intro w p hwp
          classical
          let w' : Fin n × Fin m → ℝ := fun q => if q = p then β else w q
          let fl : (Fin n → Fin m → Bool) → (Fin n → Fin m → Bool) :=
            fun σ i j => if (i, j) = p then !(σ i j) else σ i j
          have hfl_ne : ∀ (σ : Fin n → Fin m → Bool) (q : Fin n × Fin m), q ≠ p →
              fl σ q.1 q.2 = σ q.1 q.2 := by
            intro σ q hq
            simp only [fl]
            rw [if_neg]
            exact hq
          have hfl_self : ∀ (σ : Fin n → Fin m → Bool), fl σ p.1 p.2 = !(σ p.1 p.2) := by
            intro σ
            simp only [fl]
            simp
          have hfl_invol : ∀ σ : Fin n → Fin m → Bool, fl (fl σ) = σ := by
            intro σ
            funext i j
            simp only [fl]
            by_cases h : (i, j) = p <;> simp [h]
          have hfl_sum : ∀ G : (Fin n → Fin m → Bool) → ℝ, ∑ σ, G (fl σ) = ∑ σ, G σ := by
            intro G
            let E : (Fin n → Fin m → Bool) ≃ (Fin n → Fin m → Bool) :=
              ⟨fl, fl, hfl_invol, hfl_invol⟩
            exact Fintype.sum_equiv E (fun σ => G (fl σ)) G (fun σ => rfl)
          have hpairσ : ∀ σ : Fin n → Fin m → Bool,
              S σ w + S (fl σ) w ≤ S σ w' + S (fl σ) w' := by
            intro σ
            let α : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → ℝ :=
              fun f => K * ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q
            let γ : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → ℝ :=
              fun f => psi f p
            have hsplit : ∀ (e u : Fin n × Fin m → ℝ)
                (f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}),
                (∑ q : Fin n × Fin m, e q * u q * psi f q)
                  = e p * u p * psi f p + ∑ q ∈ Finset.univ.erase p, e q * u q * psi f q := by
              intro e u f
              rw [← Finset.add_sum_erase (Finset.univ) (fun q => e q * u q * psi f q)
                (Finset.mem_univ p)]
            have herase : ∀ f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ},
                (∑ q ∈ Finset.univ.erase p, eps (fl σ) q * w q * psi f q)
                  = ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q := by
              intro f
              refine Finset.sum_congr rfl (fun q hq => ?_)
              have hq' : q ≠ p := Finset.ne_of_mem_erase hq
              simp only [eps]
              rw [hfl_ne σ q hq']
            have hw'_erase : ∀ f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ},
                (∑ q ∈ Finset.univ.erase p, eps σ q * w' q * psi f q)
                  = ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q := by
              intro f
              refine Finset.sum_congr rfl (fun q hq => ?_)
              have hq' : q ≠ p := Finset.ne_of_mem_erase hq
              simp [w', hq']
            have hWerase : ∀ f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ},
                (∑ q ∈ Finset.univ.erase p, eps (fl σ) q * w' q * psi f q)
                  = ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q := by
              intro f
              refine Finset.sum_congr rfl (fun q hq => ?_)
              have hq' : q ≠ p := Finset.ne_of_mem_erase hq
              simp only [eps]
              rw [hfl_ne σ q hq']
              simp [w', hq']
            have hp : eps (fl σ) p = -eps σ p := by
              simp only [eps, hfl_self]
              cases σ p.1 p.2 <;> simp [repeatedMeasuresRademacherSign]
            have hwp' : w' p = β := by simp [w']
            have hE1 : S σ w = s.sup' hs (fun f => |α f + (K * eps σ p * w p) * γ f|) := by
              refine sup_congr _ _ (fun f => ?_)
              have hrw : K * (eps σ p * w p * psi f p
                    + ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q)
                  = K * ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q
                    + (K * eps σ p * w p) * psi f p := by ring
              rw [hsplit (eps σ) w f, hrw]
            have hE2 : S (fl σ) w = s.sup' hs (fun f => |α f - (K * eps σ p * w p) * γ f|) := by
              refine sup_congr _ _ (fun f => ?_)
              rw [hsplit (eps (fl σ)) w f, herase f]
              have hrw : K * (eps (fl σ) p * w p * psi f p
                    + ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q)
                  = K * ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q
                    - (K * eps σ p * w p) * psi f p := by
                rw [hp]; ring
              rw [hrw]
            have hE3 : S σ w' = s.sup' hs (fun f => |α f + (K * eps σ p * β) * γ f|) := by
              refine sup_congr _ _ (fun f => ?_)
              have hrw : K * (eps σ p * β * psi f p
                    + ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q)
                  = K * ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q
                    + (K * eps σ p * β) * psi f p := by ring
              rw [hsplit (eps σ) w' f, hw'_erase f, hwp', hrw]
            have hE4 : S (fl σ) w' = s.sup' hs (fun f => |α f - (K * eps σ p * β) * γ f|) := by
              refine sup_congr _ _ (fun f => ?_)
              rw [hsplit (eps (fl σ)) w' f, hWerase f, hwp']
              have hrw : K * (eps (fl σ) p * β * psi f p
                    + ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q)
                  = K * ∑ q ∈ Finset.univ.erase p, eps σ q * w q * psi f q
                    - (K * eps σ p * β) * psi f p := by
                rw [hp]; ring
              rw [hrw]
            have hDEq : |K * eps σ p * w p| ≤ |K * eps σ p * β| := by
              have h1 : |K * eps σ p * w p| = |K * eps σ p| * |w p| := by
                rw [abs_mul]
              have h2 : |K * eps σ p * β| = |K * eps σ p| * β := by
                rw [abs_mul, abs_of_nonneg hβ]
              rw [h1, h2]
              exact mul_le_mul_of_nonneg_left hwp (abs_nonneg _)
            have hres := hpair α γ (K * eps σ p * w p) (K * eps σ p * β) hDEq
            rw [hE1, hE2, hE3, hE4]
            exact hres
          have h1 : ∑ σ, (S σ w + S (fl σ) w) ≤ ∑ σ, (S σ w' + S (fl σ) w') :=
            Finset.sum_le_sum (fun σ _ => hpairσ σ)
          have e1 : ∑ σ, (S σ w + S (fl σ) w) = 2 * ∑ σ, S σ w := by
            rw [Finset.sum_add_distrib, hfl_sum (fun σ => S σ w)]
            ring
          have e2 : ∑ σ, (S σ w' + S (fl σ) w') = 2 * ∑ σ, S σ w' := by
            rw [Finset.sum_add_distrib, hfl_sum (fun σ => S σ w')]
            ring
          rw [e1, e2] at h1
          linarith
        have hchain : ∑ σ, S σ c ≤ ∑ σ, S σ (fun _ => β) := by
          have key : ∀ P : Finset (Fin n × Fin m),
              ∑ σ, S σ c ≤ ∑ σ, S σ (fun q => if q ∈ P then β else c q) := by
            intro P
            induction P using Finset.induction with
            | empty => simp
            | insert a P ha ih =>
              have hfun :
                  (fun q => if q = a then β else (fun q' => if q' ∈ P then β else c q') q)
                    = (fun q => if q ∈ insert a P then β else c q) := by
                funext q
                by_cases hq : q = a
                · subst hq; simp
                · simp [hq, Finset.mem_insert]
              rw [← hfun]
              exact le_trans ih
                (hstep (fun q => if q ∈ P then β else c q) a (by simpa [ha] using hc a))
          simpa using key Finset.univ
        have hsup_mul : ∀ (g : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → ℝ),
            s.sup' hs (fun f => β * g f) = β * s.sup' hs g := by
          intro g
          rcases eq_or_lt_of_le hβ with h0 | hpos
          · subst h0
            refine le_antisymm (Finset.sup'_le hs _ (fun f hf => by simp)) ?_
            obtain ⟨f₀, hf₀⟩ := hs
            exact le_trans (by simp)
              (Finset.le_sup' (fun f => (0 : ℝ) * g f) hf₀)
          · refine le_antisymm ?_ ?_
            · refine Finset.sup'_le hs _ (fun f hf => ?_)
              exact mul_le_mul_of_nonneg_left (Finset.le_sup' g hf) hβ
            · have hU : s.sup' hs g ≤ s.sup' hs (fun f => β * g f) / β := by
                refine Finset.sup'_le hs g (fun f hf => ?_)
                rw [le_div_iff₀ hpos]
                have h1 : β * g f ≤ s.sup' hs (fun f' => β * g f') :=
                  Finset.le_sup' (fun f' => β * g f') hf
                linarith
              have h2 : β * s.sup' hs g ≤ β * (s.sup' hs (fun f => β * g f) / β) :=
                mul_le_mul_of_nonneg_left hU hβ
              rwa [mul_div_cancel₀ _ hpos.ne'] at h2
        have hhom : ∑ σ, S σ (fun _ => β) = β * ∑ σ, S1 σ := by
          have hper : ∀ σ : Fin n → Fin m → Bool, S σ (fun _ => β) = β * S1 σ := by
            intro σ
            have hterm : ∀ f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ},
                |K * ∑ p : Fin n × Fin m, eps σ p * β * psi f p|
                  = β * |K * ∑ p : Fin n × Fin m, eps σ p * psi f p| := by
              intro f
              have hsum : (∑ p : Fin n × Fin m, eps σ p * β * psi f p)
                  = β * ∑ p : Fin n × Fin m, eps σ p * psi f p := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun p _ => by ring)
              rw [hsum]
              have hrw : K * (β * ∑ p : Fin n × Fin m, eps σ p * psi f p)
                  = β * (K * ∑ p : Fin n × Fin m, eps σ p * psi f p) := by ring
              rw [hrw, abs_mul, abs_of_nonneg hβ]
            have hS : S σ (fun _ => β)
                = s.sup' hs (fun f => β * |K * ∑ p : Fin n × Fin m, eps σ p * psi f p|) :=
              sup_congr _ _ (fun f => hterm f)
            rw [hS, hsup_mul]
          calc ∑ σ, S σ (fun _ => β) = ∑ σ, β * S1 σ :=
                Finset.sum_congr rfl (fun σ _ => hper σ)
            _ = β * ∑ σ, S1 σ := by rw [Finset.mul_sum]
        have h1 : (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, S σ c
            ≤ β * ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, S1 σ) := by
          have h2 := mul_le_mul_of_nonneg_left hchain hcnonneg
          rw [hhom] at h2
          calc (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, S σ c
              ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * (β * ∑ σ, S1 σ) := h2
            _ = β * ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, S1 σ) := by ring
        have hTnn : 0 ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ * ∑ σ, S1 σ :=
          mul_nonneg hcnonneg hnonneg
        nlinarith [h1, hTnn, hβ]
      · have hT0 : ∀ (σ : Fin n → Fin m → Bool) (w : Fin n × Fin m → ℝ), T σ w = 0 :=
          fun σ w => dif_neg hs
        have hA0 : A c = 0 := by
          simp only [A, hT0]
          simp
        have hA10 : A1 = 0 := by
          have h0 : ∀ σ : Fin n → Fin m → Bool,
              (if h : s.Nonempty then
                s.sup' h (fun f => |K * ∑ i : Fin n, ∑ j : Fin m, eps σ (i, j) * psi f (i, j)|)
              else 0) = 0 := fun σ => dif_neg hs
          simp only [A1]
          rw [Finset.sum_congr rfl (fun σ _ => h0 σ)]
          simp
        rw [hA0, hA10]
        simp
    exact hkey (fun p => SignType.sign (u p.1 (X ω p.1 p.2)) * min |u p.1 (X ω p.1 p.2)| β) hWb
  constructor
  · exact hpt
  · classical
    let G : (Fin n → Fin m → Bool) →
        {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → Ωp → ℝ :=
      fun σ f ω => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|
    let M : ℝ := |((n : ℝ) * (m : ℝ))⁻¹| * (((n : ℝ) * (m : ℝ)) * (2 * b1))
    have hMnn : (0 : ℝ) ≤ M := by
      have h1 : (0 : ℝ) ≤ ((n : ℝ) * (m : ℝ)) := by positivity
      have h2 : (0 : ℝ) ≤ 2 * b1 := by linarith
      exact mul_nonneg (abs_nonneg _) (mul_nonneg h1 h2)
    have hGmeas : ∀ (σ : Fin n → Fin m → Bool)
        (f : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ}), Measurable (G σ f) := by
      intro σ f
      refine Measurable.abs ?_
      refine Measurable.mul measurable_const ?_
      refine Finset.measurable_sum _ (fun i _ => ?_)
      refine Finset.measurable_sum _ (fun j _ => ?_)
      refine Measurable.mul measurable_const ?_
      exact ((h𝓕 f.1 f.2.1).comp (hX_meas (i, j))).sub (hf0.comp (hX_meas (i, j)))
    have hsupmeas : ∀ (hs' : s.Nonempty) (σ : Fin n → Fin m → Bool),
        Measurable (fun ω : Ωp => s.sup' hs' (fun f => G σ f ω)) := by
      intro hs' σ
      have key : ∀ (t : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ})
          (ht : t.Nonempty), Measurable (fun ω : Ωp => t.sup' ht (fun f => G σ f ω)) := by
        intro t
        induction t using Finset.induction with
        | empty => intro ht; exact absurd ht (by simp)
        | insert a u ha ih =>
          intro ht
          by_cases hu : u.Nonempty
          · have e : (fun ω : Ωp => (insert a u).sup' ht (fun f => G σ f ω))
                = (fun ω : Ωp => max (G σ a ω) (u.sup' hu (fun f => G σ f ω))) := by
              funext ω
              refine le_antisymm ?_ ?_
              · refine Finset.sup'_le ht (fun f => G σ f ω) (fun f hf => ?_)
                rw [Finset.mem_insert] at hf
                rcases hf with rfl | hf
                · exact le_max_left _ _
                · exact le_trans (Finset.le_sup' (fun f => G σ f ω) hf) (le_max_right _ _)
              · refine max_le ?_ ?_
                · exact Finset.le_sup' (fun f => G σ f ω) (Finset.mem_insert_self a u)
                · refine Finset.sup'_le hu (fun f => G σ f ω) (fun f hf => ?_)
                  exact Finset.le_sup' (fun f => G σ f ω) (Finset.mem_insert_of_mem hf)
            rw [e]
            exact Measurable.max (hGmeas σ a) (ih hu)
          · have hu0 : u = ∅ := by
              rcases Finset.eq_empty_or_nonempty u with h | h
              · exact h
              · exact absurd h hu
            subst hu0
            have e : (fun ω : Ωp => (insert a (∅ : Finset {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ})).sup' ht (fun f => G σ f ω))
                = (fun ω : Ωp => G σ a ω) := by
              funext ω
              refine le_antisymm ?_ ?_
              · refine Finset.sup'_le ht (fun f => G σ f ω) (fun f hf => ?_)
                rw [Finset.mem_insert] at hf
                rcases hf with rfl | hf
                · exact le_refl _
                · simp at hf
              · exact Finset.le_sup' (fun f => G σ f ω) (Finset.mem_insert_self a _)
            rw [e]
            exact hGmeas σ a
      exact key s hs'
    have hL'meas : Measurable (fun ω : Ωp => (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool,
          (if h : s.Nonempty then s.sup' h (fun f => G σ f ω) else 0)) := by
      refine Measurable.mul measurable_const ?_
      by_cases hs : s.Nonempty
      · have e : (fun ω : Ωp => ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then s.sup' h (fun f => G σ f ω) else 0))
            = (fun ω : Ωp => ∑ σ, s.sup' hs (fun f => G σ f ω)) := by
          funext ω
          exact Finset.sum_congr rfl (fun σ _ => dif_pos hs)
        rw [e]
        exact Finset.measurable_sum _ (fun σ _ => hsupmeas hs σ)
      · have e : (fun ω : Ωp => ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then s.sup' h (fun f => G σ f ω) else 0)) = (fun _ => (0 : ℝ)) := by
          funext ω
          exact Finset.sum_eq_zero (fun σ _ => dif_neg hs)
        rw [e]
        exact measurable_const
    have hb1nn : (0 : ℝ) ≤ 2 * b1 := by linarith
    have hL'bnd : ∀ ω : Ωp, ‖(Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool,
          (if h : s.Nonempty then s.sup' h (fun f => G σ f ω) else 0)‖ ≤
        (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ((Fintype.card (Fin n → Fin m → Bool) : ℝ) * M) := by
      intro ω
      rw [Real.norm_eq_abs]
      by_cases hs : s.Nonempty
      · have hb : ∀ σ : Fin n → Fin m → Bool, |s.sup' hs (fun f => G σ f ω)| ≤ M := by
          intro σ
          have hnn : (0 : ℝ) ≤ s.sup' hs (fun f => G σ f ω) := by
            obtain ⟨f₀, hf₀⟩ := hs
            exact le_trans (abs_nonneg _) (Finset.le_sup' (fun f => G σ f ω) hf₀)
          rw [abs_of_nonneg hnn]
          refine Finset.sup'_le hs (fun f => G σ f ω) (fun f hf => ?_)
          have hSb : |(∑ i : Fin n, ∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j)))|
              ≤ (n : ℝ) * (m : ℝ) * (2 * b1) := by
            refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
            have hinner : ∀ i : Fin n,
                |(∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j)))|
                  ≤ (m : ℝ) * (2 * b1) := by
              intro i
              refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
              have hstep : ∀ j : Fin m,
                  |repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))| ≤ 2 * b1 := by
                intro j
                have h1 : |repeatedMeasuresRademacherSign (σ i j)| = 1 := by
                  cases σ i j <;> simp [repeatedMeasuresRademacherSign]
                have h2 : |f.1 (X ω i j) - f0 (X ω i j)| ≤ 2 * b1 := by
                  have h3 := hb1_class f.1 f.2.1 (X ω i j)
                  have h4 := hb1_f0 (X ω i j)
                  have h5 : |f.1 (X ω i j) - f0 (X ω i j)|
                      ≤ |f.1 (X ω i j)| + |f0 (X ω i j)| := abs_sub _ _
                  linarith
                calc |repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|
                    = |repeatedMeasuresRademacherSign (σ i j)| * |f.1 (X ω i j) - f0 (X ω i j)| := abs_mul _ _
                  _ = |f.1 (X ω i j) - f0 (X ω i j)| := by rw [h1, one_mul]
                  _ ≤ 2 * b1 := h2
              calc ∑ j : Fin m, |repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j))|
                  ≤ ∑ j : Fin m, (2 * b1) := Finset.sum_le_sum (fun j _ => hstep j)
                _ = (m : ℝ) * (2 * b1) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            calc ∑ i : Fin n,
                  |(∑ j : Fin m, repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j)))|
                ≤ ∑ i : Fin n, (m : ℝ) * (2 * b1) := Finset.sum_le_sum (fun i _ => hinner i)
              _ = (n : ℝ) * ((m : ℝ) * (2 * b1)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ = (n : ℝ) * (m : ℝ) * (2 * b1) := by ring
          calc G σ f ω
              = |((n : ℝ) * (m : ℝ))⁻¹| * |(∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (f.1 (X ω i j) - f0 (X ω i j)))| := abs_mul _ _
            _ ≤ |((n : ℝ) * (m : ℝ))⁻¹| * ((n : ℝ) * (m : ℝ) * (2 * b1)) :=
                mul_le_mul_of_nonneg_left hSb (abs_nonneg _)
            _ = M := rfl
        have e : (∑ σ : Fin n → Fin m → Bool,
              (if h : s.Nonempty then s.sup' h (fun f => G σ f ω) else 0))
            = ∑ σ : Fin n → Fin m → Bool, s.sup' hs (fun f => G σ f ω) :=
          Finset.sum_congr rfl (fun σ _ => dif_pos hs)
        rw [e]
        have hcNN : (0 : ℝ) ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ :=
          inv_nonneg.mpr (Nat.cast_nonneg _)
        calc |(Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
              ∑ σ : Fin n → Fin m → Bool, s.sup' hs (fun f => G σ f ω)|
            = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
                |∑ σ : Fin n → Fin m → Bool, s.sup' hs (fun f => G σ f ω)| := by
              rw [abs_mul, abs_of_nonneg hcNN]
          _ ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
                ∑ σ : Fin n → Fin m → Bool, M := by
              refine mul_le_mul_of_nonneg_left ?_ hcNN
              refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
              exact Finset.sum_le_sum (fun σ _ => hb σ)
          _ = (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
                ((Fintype.card (Fin n → Fin m → Bool) : ℝ) * M) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · have e : (∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then s.sup' h (fun f => G σ f ω) else 0)) = 0 :=
          Finset.sum_eq_zero (fun σ _ => dif_neg hs)
        rw [e, mul_zero, abs_zero]
        have hcNN : (0 : ℝ) ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ) := Nat.cast_nonneg _
        refine mul_nonneg (inv_nonneg.mpr hcNN) (mul_nonneg hcNN hMnn)
    have hIntL' : Integrable (fun ω : Ωp => (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool,
          (if h : s.Nonempty then s.sup' h (fun f => G σ f ω) else 0)) μ :=
      MeasureTheory.Integrable.of_bound hL'meas.aestronglyMeasurable _
        (Filter.Eventually.of_forall hL'bnd)
    have hL_eq : (fun ω : Ωp => localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s) =
        (fun ω : Ωp => (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
          ∑ σ : Fin n → Fin m → Bool,
            (if h : s.Nonempty then s.sup' h (fun f => G σ f ω) else 0)) := by
      funext ω
      simp only [localizedRademacherFiniteAverage]
      congr 1
    have hIntL : Integrable (fun ω : Ωp => localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s) μ :=
      hIntL'.congr (Filter.Eventually.of_forall (fun ω => (congrFun hL_eq ω).symm))
    have hsupnn : ∀ (h : s.Nonempty)
        (g : {f : 𝒳 → ℝ // f ∈ 𝓕 ∧ integratedSquaredError Px f f0 ≤ ρ} → ℝ),
        (∀ f, 0 ≤ g f) → 0 ≤ s.sup' h g := by
      intro h g hg
      obtain ⟨f₀, hf₀⟩ := h
      exact le_trans (hg f₀) (Finset.le_sup' g hf₀)
    have hA_nonneg : ∀ᵐ ω ∂μ, (0 : ℝ) ≤ (Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
        ∑ σ : Fin n → Fin m → Bool,
          (if h : s.Nonempty then
            s.sup' h (fun f => |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) *
                    (SignType.sign (u i (X ω i j)) * min |u i (X ω i j)| β) *
                    (f.1 (X ω i j) - f0 (X ω i j))|)
          else 0) := by
      refine Filter.Eventually.of_forall (fun ω => ?_)
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun σ _ => ?_))
      split_ifs with hs'
      · exact hsupnn hs' _ (fun f => abs_nonneg _)
      · exact le_refl _
    have hInt2 : Integrable
        (fun ω : Ωp => 2 * β * localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s) μ :=
      hIntL.const_mul (2 * β)
    rw [← MeasureTheory.integral_const_mul (2 * β)
      (fun ω : Ωp => localizedRademacherFiniteAverage Px 𝓕 f0 ρ (X ω) s)]
    refine MeasureTheory.integral_mono_of_nonneg ?_ hInt2 ?_
    · exact hA_nonneg
    · exact Filter.Eventually.of_forall hpt
  /- @proof-region region.target-node.session.f9bf071a43aebff7 end -/

end

end Statlib.Imported

