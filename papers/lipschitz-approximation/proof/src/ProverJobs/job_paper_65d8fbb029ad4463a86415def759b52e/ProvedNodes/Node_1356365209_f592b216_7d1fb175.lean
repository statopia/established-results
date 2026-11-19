import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2901989871_1f6e8dc5_68c537ad
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_562653455_ec8c2899_1c6c3551

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e


open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1356365209_f592b216 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (B : ℝ) (hB : 0 ≤ B)
    (f : (Fin d → ℝ) → ℝ) (hf : Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f)
    (h : Fin d → ℝ) (hh : ∀ k : Fin d, 0 < h k ∧ h k ≤ 1)
    (x0 : Fin d → ℝ) (hx0 : ∀ k : Fin d, h k / 2 ≤ x0 k ∧ x0 k ≤ 1 - h k / 2)
    (hD : Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0 ≠ 0)
    (gamma : Fin d → ℝ) (hgamma : ∀ k : Fin d, 0 ≤ gamma k ∧ gamma k ≤ 2)
    (hgammas : (∑ k : Fin d, gamma k) < s),
    |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k) := by
  /- @proof-region region.target-node.session.3b5dcee79f24fcb2 begin -/
  intro d hd s hs B hB f hf h hh x0 hx0 hD gamma hgamma hgammas
  classical
  have hconv := statopia_math_node_2901989871_1f6e8dc5 d hd h (fun k => (hh k).1) B hB
    (Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0) hD
  set frac : (Fin d → ℝ) → Finset (Fin d) :=
    fun δ => Finset.univ.filter (fun k => 0 < δ k ∧ δ k < 2) with hfrac
  have frac_card : ∀ δ : Fin d → ℝ,
      (frac δ).card = (Finset.univ.filter (fun k => 0 < δ k ∧ δ k < 2)).card := by
    intro δ
    simp [hfrac]
  have frac_mem : ∀ (δ : Fin d → ℝ) (k : Fin d), k ∈ frac δ ↔ (0 < δ k ∧ δ k < 2) := by
    intro δ k
    rw [hfrac]
    simp
  have hterm : ∀ δ : Fin d → ℝ, (∀ k : Fin d, 0 ≤ δ k ∧ δ k ≤ 2) →
      (∑ k : Fin d, δ k) < s → (frac δ).card ≤ 1 →
      |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (δ k) :=
    fun δ hδ hδs hc =>
      statopia_math_node_562653455_ec8c2899 d hd s hs B hB f hf h hh x0 hx0 δ hδ hδs
        (by rw [← frac_card δ]; exact hc)
  have key : ∀ n : ℕ, ∀ δ : Fin d → ℝ, (∀ k : Fin d, 0 ≤ δ k ∧ δ k ≤ 2) →
      (∑ k : Fin d, δ k) < s → (frac δ).card ≤ n →
      |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (δ k) := by
    intro n
    induction n with
    | zero =>
      intro δ hδ hδs hc
      exact hterm δ hδ hδs (by omega)
    | succ n ih =>
      intro δ hδ hδs hc
      by_cases hc1 : (frac δ).card ≤ 1
      · exact hterm δ hδ hδs hc1
      · push_neg at hc1
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hc1
        simp only [frac_mem] at hi hj
        have him : i ∈ frac δ := (frac_mem δ i).mpr hi
        have hjm : j ∈ frac δ := (frac_mem δ j).mpr hj
        have hji : j ≠ i := Ne.symm hij
        set a : ℝ := min (2 - δ i) (δ j) with ha
        set b : ℝ := min (δ i) (2 - δ j) with hb
        set δp : Fin d → ℝ :=
          fun k => δ k + (if k = i then a else 0) - (if k = j then a else 0) with hδp
        set δq : Fin d → ℝ :=
          fun k => δ k - (if k = i then b else 0) + (if k = j then b else 0) with hδq
        set t : ℝ := b / (a + b) with ht
        have ha1 : a ≤ 2 - δ i := by rw [ha]; exact min_le_left _ _
        have ha2 : a ≤ δ j := by rw [ha]; exact min_le_right _ _
        have ha0 : 0 < a := by rw [ha]; exact lt_min (by linarith [hi.2]) hj.1
        have hb1 : b ≤ δ i := by rw [hb]; exact min_le_left _ _
        have hb2 : b ≤ 2 - δ j := by rw [hb]; exact min_le_right _ _
        have hb0 : 0 < b := by rw [hb]; exact lt_min hi.1 (by linarith [hj.2])
        have hpi : δp i = δ i + a := by simp [hδp, hij]
        have hpj : δp j = δ j - a := by simp [hδp, hji]
        have hqi : δq i = δ i - b := by simp [hδq, hij]
        have hqj : δq j = δ j + b := by simp [hδq, hji]
        have hp_range : ∀ k : Fin d, 0 ≤ δp k ∧ δp k ≤ 2 := by
          intro k
          by_cases hki : k = i
          · rw [hki, hpi]
            exact ⟨by linarith, by linarith⟩
          · by_cases hkj : k = j
            · rw [hkj, hpj]
              exact ⟨by linarith, by linarith⟩
            · have hk : δp k = δ k := by simp [hδp, hki, hkj]
              rw [hk]
              exact hδ k
        have hq_range : ∀ k : Fin d, 0 ≤ δq k ∧ δq k ≤ 2 := by
          intro k
          by_cases hki : k = i
          · rw [hki, hqi]
            exact ⟨by linarith, by linarith⟩
          · by_cases hkj : k = j
            · rw [hkj, hqj]
              exact ⟨by linarith, by linarith⟩
            · have hk : δq k = δ k := by simp [hδq, hki, hkj]
              rw [hk]
              exact hδ k
        have hsum_ite : ∀ (c : ℝ) (m : Fin d), (∑ k : Fin d, (if k = m then c else 0)) = c := by
          intro c m
          simp
        have hsp : (∑ k : Fin d, δp k) = ∑ k : Fin d, δ k := by
          have h1 : ∀ k : Fin d,
              δp k = δ k + (if k = i then a else 0) - (if k = j then a else 0) := by
            intro k; simp [hδp]
          simp only [h1]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_ite a i, hsum_ite a j]
          ring
        have hsq : (∑ k : Fin d, δq k) = ∑ k : Fin d, δ k := by
          have h1 : ∀ k : Fin d,
              δq k = δ k - (if k = i then b else 0) + (if k = j then b else 0) := by
            intro k; simp [hδq]
          simp only [h1]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_ite b i, hsum_ite b j]
          ring
        have hta : t * a = (1 - t) * b := by
          rw [ht]
          have hab : a + b ≠ 0 := by linarith
          field_simp
          ring
        have hcomb : ∀ k : Fin d, t * δp k + (1 - t) * δq k = δ k := by
          intro k
          by_cases hki : k = i
          · rw [hki, hpi, hqi]
            nlinarith [hta]
          · by_cases hkj : k = j
            · rw [hkj, hpj, hqj]
              nlinarith [hta]
            · have hp : δp k = δ k := by simp [hδp, hki, hkj]
              have hq : δq k = δ k := by simp [hδq, hki, hkj]
              rw [hp, hq]
              ring
        have ht0 : 0 ≤ t := by rw [ht]; positivity
        have ht1 : t ≤ 1 := by
          rw [ht]
          rw [div_le_one (by linarith : (0 : ℝ) < a + b)]
          linarith
        have hsubp : frac δp ⊆ frac δ := by
          intro k hk
          simp only [frac_mem] at hk ⊢
          by_cases hki : k = i
          · rw [hki]; exact hi
          · by_cases hkj : k = j
            · rw [hkj]; exact hj
            · have hk' : δp k = δ k := by simp [hδp, hki, hkj]
              rw [← hk']; exact hk
        have hcardp : (frac δp).card ≤ n := by
          rcases le_total (2 - δ i) (δ j) with hle | hle
          · have haeq : a = 2 - δ i := by rw [ha]; exact min_eq_left hle
            have hip : δp i = 2 := by rw [hpi, haeq]; ring
            have hni : i ∉ frac δp := by rw [frac_mem]; simp [hip]
            have hsube : frac δp ⊆ (frac δ).erase i := by
              intro k hk
              exact Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hk), hsubp hk⟩
            have hce : ((frac δ).erase i).card = (frac δ).card - 1 :=
              Finset.card_erase_of_mem him
            have hle2 : (frac δp).card ≤ ((frac δ).erase i).card := Finset.card_le_card hsube
            omega
          · have haeq : a = δ j := by rw [ha]; exact min_eq_right hle
            have hjp : δp j = 0 := by rw [hpj, haeq]; ring
            have hnj : j ∉ frac δp := by rw [frac_mem]; simp [hjp]
            have hsube : frac δp ⊆ (frac δ).erase j := by
              intro k hk
              exact Finset.mem_erase.mpr ⟨fun h => hnj (h ▸ hk), hsubp hk⟩
            have hce : ((frac δ).erase j).card = (frac δ).card - 1 :=
              Finset.card_erase_of_mem hjm
            have hle2 : (frac δp).card ≤ ((frac δ).erase j).card := Finset.card_le_card hsube
            omega
        have hsubq : frac δq ⊆ frac δ := by
          intro k hk
          simp only [frac_mem] at hk ⊢
          by_cases hki : k = i
          · rw [hki]; exact hi
          · by_cases hkj : k = j
            · rw [hkj]; exact hj
            · have hk' : δq k = δ k := by simp [hδq, hki, hkj]
              rw [← hk']; exact hk
        have hcardq : (frac δq).card ≤ n := by
          rcases le_total (δ i) (2 - δ j) with hle | hle
          · have hbeq : b = δ i := by rw [hb]; exact min_eq_left hle
            have hqi' : δq i = 0 := by rw [hqi, hbeq]; ring
            have hni : i ∉ frac δq := by rw [frac_mem]; simp [hqi']
            have hsube : frac δq ⊆ (frac δ).erase i := by
              intro k hk
              exact Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hk), hsubq hk⟩
            have hce : ((frac δ).erase i).card = (frac δ).card - 1 :=
              Finset.card_erase_of_mem him
            have hle2 : (frac δq).card ≤ ((frac δ).erase i).card := Finset.card_le_card hsube
            omega
          · have hbeq : b = 2 - δ j := by rw [hb]; exact min_eq_right hle
            have hqj' : δq j = 2 := by rw [hqj, hbeq]; ring
            have hnj : j ∉ frac δq := by rw [frac_mem]; simp [hqj']
            have hsube : frac δq ⊆ (frac δ).erase j := by
              intro k hk
              exact Finset.mem_erase.mpr ⟨fun h => hnj (h ▸ hk), hsubq hk⟩
            have hce : ((frac δ).erase j).card = (frac δ).card - 1 :=
              Finset.card_erase_of_mem hjm
            have hle2 : (frac δq).card ≤ ((frac δ).erase j).card := Finset.card_le_card hsube
            omega
        have hbp : |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤
            (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (δp k) :=
          ih δp hp_range (by rw [hsp]; exact hδs) hcardp
        have hbq : |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤
            (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (δq k) :=
          ih δq hq_range (by rw [hsq]; exact hδs) hcardq
        have hmain := hconv.2 δp δq t ht0 ht1 hbp hbq
        have hprod : (∏ k : Fin d, (h k) ^ ((t • δp + (1 - t) • δq) k))
            = ∏ k : Fin d, (h k) ^ (δ k) := by
          refine Finset.prod_congr rfl ?_
          intro k _hk
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hcomb k]
        rw [hprod] at hmain
        exact hmain
  have hfin : |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k) :=
    key d gamma hgamma hgammas (by
      have hcl : (frac gamma).card ≤ (Finset.univ : Finset (Fin d)).card := by
        rw [frac_card gamma]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      simpa using hcl)
  exact hfin
  /- @proof-region region.target-node.session.3b5dcee79f24fcb2 end -/

end Statlib.Imported
end

