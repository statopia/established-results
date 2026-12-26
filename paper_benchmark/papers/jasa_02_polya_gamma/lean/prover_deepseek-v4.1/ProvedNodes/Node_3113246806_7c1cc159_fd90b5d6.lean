import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem infinite_pi_head_tail_product_7c1cc159 : ∀ (b : ℝ) (hb : 0 < b),
    Measure.map (fun g : ℕ → ℝ => (g 0, fun k : ℕ => g (k + 1)))
        (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) =
      (ProbabilityTheory.gammaMeasure b 1).prod
        (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) := by
  /- @proof-region region.target-node.session.797228fa78f48f8e begin -/
  intro b hb
  letI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  have h_meas_split :
      Measurable (fun g : ℕ → ℝ => (g 0, fun k : ℕ => g (k + 1))) := by
    exact Measurable.prodMk (measurable_pi_apply (0 : ℕ))
      (measurable_pi_iff.mpr fun k => measurable_pi_apply (k + 1))
  let join : ℝ × (ℕ → ℝ) → (ℕ → ℝ) := fun p n =>
    match n with
    | 0 => p.1
    | k + 1 => p.2 k
  have h_meas_join : Measurable join := by
    rw [measurable_pi_iff]
    intro n
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  let e : (ℕ → ℝ) ≃ᵐ ℝ × (ℕ → ℝ) :=
    { toFun := fun g => (g 0, fun k : ℕ => g (k + 1))
      invFun := join
      left_inv := by
        intro g
        funext n
        cases n <;> rfl
      right_inv := by
        intro p
        cases p with
        | mk x g => rfl
      measurable_toFun := h_meas_split
      measurable_invFun := h_meas_join }
  let Q : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  let ν : Measure (ℕ → ℝ) :=
    Measure.map join ((ProbabilityTheory.gammaMeasure b 1).prod Q)
  have hν : ν = Q := by
    change ν = Measure.infinitePi
      (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
    refine Measure.eq_infinitePi
      (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) ?_
    intro s t ht
    let F : Finset ℕ :=
      s.preimage Nat.succ (fun a _ c _ h => Nat.succ_injective h)
    let A : Set ℝ := if (0 : ℕ) ∈ s then t 0 else Set.univ
    let C : Set (ℕ → ℝ) := ((F : Set ℕ)).pi (fun k : ℕ => t (k + 1))
    have hs_meas : MeasurableSet (((s : Set ℕ)).pi t) :=
      MeasurableSet.pi (Finset.countable_toSet s) (fun i _ => ht i)
    change Measure.map join
        ((ProbabilityTheory.gammaMeasure b 1).prod Q) (((s : Set ℕ)).pi t) =
      ∏ i ∈ s, ProbabilityTheory.gammaMeasure b 1 (t i)
    rw [Measure.map_apply h_meas_join hs_meas]
    have hpre : join ⁻¹' (((s : Set ℕ)).pi t) = A ×ˢ C := by
      ext p
      constructor
      · intro hp
        constructor
        · by_cases h0 : 0 ∈ s
          · simp only [A, h0, dif_pos]
            simpa [join] using hp 0 h0
          · simp [A, h0]
        · intro k hk
          have hkF : k ∈ F := by simpa using hk
          have hk' : k + 1 ∈ s := by
            simpa using Finset.mem_preimage.mp hkF
          simpa [join] using hp (k + 1) hk'
      · rintro ⟨hx, hh⟩ i hi
        cases i with
        | zero =>
            have h0s : (0 : ℕ) ∈ s := by simpa using hi
            simpa [A, join, h0s] using hx
        | succ k =>
            have hiS : k + 1 ∈ s := by simpa using hi
            have hkF : k ∈ F := Finset.mem_preimage.mpr hiS
            simpa [join] using hh k (by simpa using hkF)
    rw [hpre, Measure.prod_prod]
    let S : Set ((i : ↥F) → ℝ) :=
      Set.univ.pi (fun i : ↥F => t ((i : ℕ) + 1))
    have hS_meas : MeasurableSet S :=
      MeasurableSet.univ_pi (fun i : ↥F => ht ((i : ℕ) + 1))
    have hC_eq : C = cylinder F S := by
      ext h
      simp [C, S, cylinder, Set.pi]
    have hQC : Q C =
        ∏ k ∈ F, ProbabilityTheory.gammaMeasure b 1 (t (k + 1)) := by
      rw [hC_eq]
      change (Measure.infinitePi
          (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)) (cylinder F S) = _
      rw [Measure.infinitePi_cylinder
        (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) hS_meas]
      rw [Measure.pi_pi]
      exact Finset.prod_coe_sort F
        (fun k : ℕ => ProbabilityTheory.gammaMeasure b 1 (t (k + 1)))
    have hF_image : Finset.image Nat.succ F = s.erase 0 := by
      ext i
      cases i with
      | zero => simp [F]
      | succ k => simp [F, Finset.mem_preimage]
    have hF_prod :
        ∏ k ∈ F, ProbabilityTheory.gammaMeasure b 1 (t (k + 1)) =
          ∏ i ∈ s.erase 0, ProbabilityTheory.gammaMeasure b 1 (t i) := by
      have hinj : Set.InjOn Nat.succ (↑F : Set ℕ) :=
        fun a _ c _ h => Nat.succ_injective h
      have h := Finset.prod_image (s := F) (g := Nat.succ)
        (f := fun i : ℕ => ProbabilityTheory.gammaMeasure b 1 (t i)) hinj
      rw [hF_image] at h
      exact h.symm
    rw [hQC, hF_prod]
    by_cases h0 : 0 ∈ s
    · have hprod := Finset.prod_erase_mul s
        (fun i : ℕ => ProbabilityTheory.gammaMeasure b 1 (t i)) h0
      simp only [A, h0, dif_pos]
      simpa [mul_comm] using hprod
    · simp [A, h0]
  have hcomp :
      (fun g : ℕ → ℝ => (g 0, fun k : ℕ => g (k + 1))) ∘ join = id := by
    funext p
    cases p with
    | mk x g => rfl
  have hstep :
      Measure.map (fun g : ℕ → ℝ => (g 0, fun k : ℕ => g (k + 1))) ν =
        (ProbabilityTheory.gammaMeasure b 1).prod Q := by
    change Measure.map (fun g : ℕ → ℝ => (g 0, fun k : ℕ => g (k + 1)))
        (Measure.map join ((ProbabilityTheory.gammaMeasure b 1).prod Q)) =
      (ProbabilityTheory.gammaMeasure b 1).prod Q
    rw [Measure.map_map h_meas_split h_meas_join]
    simp [hcomp]
  simpa [hν] using hstep
  /- @proof-region region.target-node.session.797228fa78f48f8e end -/

end Statlib.Imported
