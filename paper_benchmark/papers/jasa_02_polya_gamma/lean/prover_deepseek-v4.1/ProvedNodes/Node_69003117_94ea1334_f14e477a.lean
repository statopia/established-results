import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem infinite_pi_cons_map_prod_94ea1334 : ∀ (gamma : Measure ℝ) [IsProbabilityMeasure gamma]
    (nu : Measure (ℕ → ℝ))
    (hnu : nu = Measure.infinitePi (fun _ : ℕ => gamma)),
    Measurable (fun p : (ℕ → ℝ) × ℝ =>
        fun n : ℕ => Nat.rec (motive := fun _ => ℝ) p.2 (fun k _ => p.1 k) n) ∧
      Measure.map
        (fun p : (ℕ → ℝ) × ℝ =>
          fun n : ℕ => Nat.rec (motive := fun _ => ℝ) p.2 (fun k _ => p.1 k) n)
        (Measure.prod nu gamma) = nu := by
  /- @proof-region region.target-node.session.b3cb2b39b121b6a2 begin -/
  intro gamma _
  intro nu hnu
  let c : (ℕ → ℝ) × ℝ → (ℕ → ℝ) :=
    fun p n => Nat.rec (motive := fun _ => ℝ) p.2 (fun k _ => p.1 k) n
  have hc : Measurable c := by
    rw [measurable_pi_iff]
    intro n
    cases n with
    | zero =>
        simpa [c] using
          (measurable_snd : Measurable (Prod.snd : (ℕ → ℝ) × ℝ → ℝ))
    | succ n => exact (measurable_pi_apply n).comp measurable_fst
  change Measurable c ∧ Measure.map c (Measure.prod nu gamma) = nu
  refine ⟨hc, ?_⟩
  rw [hnu]
  apply Measure.eq_infinitePi (fun _ : ℕ => gamma)
  intro s t ht
  have hpi : MeasurableSet ((↑s : Set ℕ).pi t) := by
    exact MeasurableSet.pi (s.finite_toSet.countable) (fun i _ => ht i)
  rw [Measure.map_apply hc hpi]
  let s' : Finset ℕ :=
    (s.erase 0).preimage Nat.succ Nat.succ_injective.injOn
  by_cases h0 : (0 : ℕ) ∈ s
  · have hpre :
        c ⁻¹' ((↑s : Set ℕ).pi t) =
          ((↑s' : Set ℕ).pi (fun k => t (k + 1))) ×ˢ t 0 := by
      ext p
      rcases p with ⟨h, x⟩
      constructor
      · intro hp
        refine ⟨?_, ?_⟩
        · intro k hk
          have hk' : k + 1 ∈ s := by simpa [s'] using hk
          simpa [c] using hp (k + 1) hk'
        · simpa [c] using hp 0 h0
      · rintro ⟨hh, hx⟩ n hn
        by_cases hn0 : n = 0
        · subst n
          simpa [c] using hx
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          have hkin : k ∈ s' := by simpa [s'] using hn
          simpa [c] using hh k hkin
    rw [hpre, Measure.prod_prod]
    rw [Measure.infinitePi_pi (fun _ : ℕ => gamma) (fun i _ => ht (i + 1))]
    have hshift :
        (∏ x ∈ s', gamma (t (x + 1))) =
          ∏ x ∈ s.erase 0, gamma (t x) := by
      exact Finset.prod_preimage Nat.succ (s.erase 0)
        Nat.succ_injective.injOn (fun x => gamma (t x))
        (by
          intro x hx hxrange
          have hxne : x ≠ 0 := (Finset.mem_erase.mp hx).1
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hxne
          exact False.elim (hxrange ⟨k, hk.symm⟩))
    rw [hshift, Finset.prod_erase_mul s (fun i => gamma (t i)) h0]
  · have hs_erase : s.erase 0 = s := by
      ext n
      simp only [Finset.mem_erase]
      constructor
      · exact fun h => h.2
      · intro hn
        exact ⟨fun hn0 => h0 (hn0 ▸ hn), hn⟩
    have hpre :
        c ⁻¹' ((↑s : Set ℕ).pi t) =
          ((↑s' : Set ℕ).pi (fun k => t (k + 1))) ×ˢ Set.univ := by
      ext p
      rcases p with ⟨h, x⟩
      constructor
      · intro hp
        refine ⟨?_, trivial⟩
        intro k hk
        have hk' : k + 1 ∈ s := by
          have hk'' : k + 1 ∈ s.erase 0 := by simpa [s'] using hk
          simpa [hs_erase] using hk''
        simpa [c] using hp (k + 1) hk'
      · rintro ⟨hh, _⟩ n hn
        have hn0 : n ≠ 0 := by
          intro hzero
          subst n
          exact h0 hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hkin : k ∈ s' := by
          exact Finset.mem_preimage.mpr (by simpa [hs_erase] using hn)
        simpa [c] using hh k hkin
    rw [hpre, Measure.prod_prod]
    rw [Measure.infinitePi_pi (fun _ : ℕ => gamma) (fun i _ => ht (i + 1))]
    have hshift :
        (∏ x ∈ s', gamma (t (x + 1))) = ∏ x ∈ s, gamma (t x) := by
      have hbase :
          (∏ x ∈ s', gamma (t (x + 1))) =
            ∏ x ∈ s.erase 0, gamma (t x) := by
        exact Finset.prod_preimage Nat.succ (s.erase 0)
          Nat.succ_injective.injOn (fun x => gamma (t x))
          (by
            intro x hx hxrange
            have hxne : x ≠ 0 := (Finset.mem_erase.mp hx).1
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hxne
            exact False.elim (hxrange ⟨k, hk.symm⟩))
      simpa [hs_erase] using hbase
    rw [hshift]
    simp
  /- @proof-region region.target-node.session.b3cb2b39b121b6a2 end -/

end Statlib.Imported
