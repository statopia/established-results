import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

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
theorem statopia_math_node_3418861964_c66976b6 : ∀ (K : ℕ) (hK : 1 ≤ K) (f : (Fin 1 → ℝ) → ℝ)
    (x : Fin 1 → ℝ) (hx : x ∈ unitCube 1),
    interp0 1 (2 * K) f x
      = interp0 1 K f x
        + ∑ k ∈ Finset.range K,
            (2 * (f (gridVertex 1 (2 * K) (fun _ : Fin 1 => 2 * k + 1))
                  - (f (gridVertex 1 K (fun _ : Fin 1 => k))
                      + f (gridVertex 1 K (fun _ : Fin 1 => k + 1))) / 2) * (K : ℝ))
              * (max (x ⟨0, Nat.zero_lt_one⟩ - (k : ℝ) / (K : ℝ)) 0
                  - 2 * max (x ⟨0, Nat.zero_lt_one⟩ - ((k : ℝ) + 1 / 2) / (K : ℝ)) 0
                  + max (x ⟨0, Nat.zero_lt_one⟩ - ((k : ℝ) + 1) / (K : ℝ)) 0) := by
  /- @proof-region region.target-node.session.a3336846556081ff begin -/
  intro K hK f x hx
  have hKpos : (0:ℝ) < (K:ℝ) := by
    have h1 : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
    linarith
  have hKne : (K:ℝ) ≠ 0 := ne_of_gt hKpos
  set t : ℝ := x ⟨0, Nat.zero_lt_one⟩ with ht
  have ht0 : 0 ≤ t := by
    have h := hx.1
    simpa [ht] using h ⟨0, Nat.zero_lt_one⟩
  have ht1 : t ≤ 1 := by
    have h := hx.2
    simpa [ht] using h ⟨0, Nat.zero_lt_one⟩
  have hwt : ∀ (n c : ℕ), gridWeight 1 n (fun _ : Fin 1 => c) x
      = max 0 (1 - |(n:ℝ) * t - (c:ℝ)|) := by
    intro n c
    rw [gridWeight, Fin.prod_univ_succ]
    simp [ht]
  have hvr : ∀ (n c : ℕ), gridVertex 1 n (fun _ : Fin 1 => c) = fun _ : Fin 1 => (c:ℝ)/(n:ℝ) := by
    intro n c
    rfl
  have hcol : ∀ (n : ℕ), interp0 1 n f x
      = ∑ c ∈ Finset.range (n + 1), max 0 (1 - |(n:ℝ) * t - (c:ℝ)|) * f (fun _ : Fin 1 => (c:ℝ) / (n:ℝ)) := by
    intro n
    have himg : Fintype.piFinset (fun _ : Fin 1 => Finset.range (n + 1))
        = (Finset.range (n + 1)).image (fun c => (fun _ : Fin 1 => c)) := by
      ext τ
      simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        exact ⟨τ ⟨0, Nat.zero_lt_one⟩, h ⟨0, Nat.zero_lt_one⟩,
          by funext i; exact congrArg τ (Subsingleton.elim ⟨0, Nat.zero_lt_one⟩ i)⟩
      · rintro ⟨c, hc, rfl⟩ i
        exact hc
    have hinj : ∀ a ∈ Finset.range (n+1), ∀ b ∈ Finset.range (n+1),
        (fun _ : Fin 1 => a) = (fun _ : Fin 1 => b) → a = b := by
      intro a _ b _ hab
      have h := congrFun hab ⟨0, Nat.zero_lt_one⟩
      simpa using h
    have hstep : (∑ τ ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range (n + 1)),
          gridWeight 1 n τ x * f (gridVertex 1 n τ))
        = ∑ c ∈ Finset.range (n + 1),
            gridWeight 1 n (fun _ : Fin 1 => c) x * f (gridVertex 1 n (fun _ : Fin 1 => c)) := by
      rw [himg]
      exact Finset.sum_image hinj
    have hmain : (∑ τ ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range (n + 1)),
          gridWeight 1 n τ x * f (gridVertex 1 n τ))
        = ∑ c ∈ Finset.range (n + 1), max 0 (1 - |(n:ℝ) * t - (c:ℝ)|) * f (fun _ : Fin 1 => (c:ℝ) / (n:ℝ)) := by
      rw [hstep]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [hwt n c, hvr n c]
    exact hmain
  have hex : ∀ (n : ℕ) (s : ℝ), 0 ≤ s → s < (n:ℝ) → ∃ k, k < n ∧ (k:ℝ) ≤ s ∧ s ≤ (k:ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
      intro s hs0 hs
      exact absurd hs (by push_cast; linarith)
    | succ n ih =>
      intro s hs0 hs
      by_cases h : s < (n:ℝ)
      · obtain ⟨k, hk, h1, h2⟩ := ih s hs0 h
        exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
      · push_neg at h
        exact ⟨n, Nat.lt_succ_self n, h, by push_cast at hs ⊢; linarith⟩
  obtain ⟨k, hkK, hkle, hkhi⟩ : ∃ k, k < K ∧ (k:ℝ) ≤ (K:ℝ) * t ∧ (K:ℝ) * t ≤ (k:ℝ) + 1 := by
    have hs0 : 0 ≤ (K:ℝ) * t := mul_nonneg (le_of_lt hKpos) ht0
    have hsK : (K:ℝ) * t ≤ (K:ℝ) := by
      have h := mul_le_mul_of_nonneg_left ht1 (le_of_lt hKpos)
      simpa using h
    rcases lt_or_eq_of_le hsK with h | h
    · exact hex K _ hs0 h
    · refine ⟨K - 1, by omega, ?_, ?_⟩
      · have hc : ((K - 1 : ℕ) : ℝ) = (K:ℝ) - 1 := by
          rw [Nat.cast_sub (R := ℝ) hK]; norm_num
        rw [hc]; linarith
      · have hc : ((K - 1 : ℕ) : ℝ) = (K:ℝ) - 1 := by
          rw [Nat.cast_sub (R := ℝ) hK]; norm_num
        rw [hc]; linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (K:ℝ) * t = (k:ℝ) + u := ⟨(K:ℝ) * t - (k:ℝ), by ring⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hcK : ((2*K:ℕ):ℝ) = 2 * (K:ℝ) := by push_cast; ring
  have hck : ((2*k:ℕ):ℝ) = 2 * (k:ℝ) := by push_cast; ring
  have hck1 : ((2*k+1:ℕ):ℝ) = 2 * (k:ℝ) + 1 := by push_cast; ring
  have hck2 : ((2*k+2:ℕ):ℝ) = 2 * (k:ℝ) + 2 := by push_cast; ring
  have hK1 : ((k+1:ℕ):ℝ) = (k:ℝ) + 1 := by push_cast; ring
  have hu2 : ((2*K:ℕ):ℝ) * t = 2 * (k:ℝ) + 2 * u := by rw [hcK]; linarith
  have hprune1 : ∀ (N a : ℕ) (g : ℕ → ℝ), a < N → (∀ c, c ≠ a → g c = 0) →
      ∑ c ∈ Finset.range N, g c = g a := by
    intro N a g hN hz
    obtain ⟨m, rfl⟩ : ∃ m, N = a + 1 + m := ⟨N - (a + 1), by omega⟩
    have h0 : ∑ x ∈ Finset.range m, g (a + 1 + x) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      exact hz (a + 1 + x) (by omega)
    have hz0 : ∑ c ∈ Finset.range a, g c = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hx' : x < a := Finset.mem_range.mp hx
      exact hz x (by omega)
    have h1 : ∑ c ∈ Finset.range (a + 1), g c = g a := by
      rw [Finset.sum_range_succ, hz0, zero_add]
    rw [Finset.sum_range_add, h0, add_zero, h1]
  have hprune2 : ∀ (N a : ℕ) (g : ℕ → ℝ), a + 1 < N →
      (∀ c, c ≠ a → c ≠ a + 1 → g c = 0) → ∑ c ∈ Finset.range N, g c = g a + g (a + 1) := by
    intro N a g hN hz
    obtain ⟨m, rfl⟩ : ∃ m, N = a + 2 + m := ⟨N - (a + 2), by omega⟩
    have h0 : ∑ x ∈ Finset.range m, g (a + 2 + x) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      exact hz (a + 2 + x) (by omega) (by omega)
    have hz0 : ∑ c ∈ Finset.range a, g c = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hx' : x < a := Finset.mem_range.mp hx
      exact hz x (by omega) (by omega)
    have h1 : ∑ c ∈ Finset.range (a + 2), g c = g a + g (a + 1) := by
      rw [show a + 2 = (a + 1) + 1 from by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        hz0, zero_add]
    rw [Finset.sum_range_add, h0, add_zero, h1]
  have hprune3 : ∀ (N a : ℕ) (g : ℕ → ℝ), a + 2 < N →
      (∀ c, c ≠ a → c ≠ a + 1 → c ≠ a + 2 → g c = 0) →
      ∑ c ∈ Finset.range N, g c = g a + g (a + 1) + g (a + 2) := by
    intro N a g hN hz
    obtain ⟨m, rfl⟩ : ∃ m, N = a + 3 + m := ⟨N - (a + 3), by omega⟩
    have h0 : ∑ x ∈ Finset.range m, g (a + 3 + x) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      exact hz (a + 3 + x) (by omega) (by omega) (by omega)
    have hz0 : ∑ c ∈ Finset.range a, g c = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hx' : x < a := Finset.mem_range.mp hx
      exact hz x (by omega) (by omega) (by omega)
    have h1 : ∑ c ∈ Finset.range (a + 3), g c = g a + g (a + 1) + g (a + 2) := by
      rw [show a + 3 = (a + 2) + 1 from by omega, Finset.sum_range_succ,
        show a + 2 = (a + 1) + 1 from by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        hz0, zero_add]
    rw [Finset.sum_range_add, h0, add_zero, h1]
  have hzeroC : ∀ c : ℕ, c ≠ k → c ≠ k + 1 → max 0 (1 - |(K:ℝ) * t - (c:ℝ)|) = 0 := by
    intro c h1 h2
    have hge : 1 ≤ |(K:ℝ) * t - (c:ℝ)| := by
      by_cases hc : c ≤ k
      · have hc' : (c:ℝ) + 1 ≤ (k:ℝ) := by
          have hh : c + 1 ≤ k := by omega
          exact_mod_cast hh
        rw [abs_of_nonneg (by linarith)]
        linarith
      · push_neg at hc
        have hc' : (k:ℝ) + 2 ≤ (c:ℝ) := by
          have hh : k + 2 ≤ c := by omega
          exact_mod_cast hh
        rw [abs_of_nonpos (by linarith)]
        linarith
    exact max_eq_left (by linarith)
  have hzeroF : ∀ c : ℕ, c ≠ 2*k → c ≠ 2*k+1 → c ≠ 2*k+2 →
      max 0 (1 - |((2*K:ℕ):ℝ) * t - (c:ℝ)|) = 0 := by
    intro c h1 h2 h3
    have hge : 1 ≤ |((2*K:ℕ):ℝ) * t - (c:ℝ)| := by
      by_cases hc : c ≤ 2*k
      · have hc'' : (c:ℝ) + 1 ≤ 2*(k:ℝ) := by
          have hh : c + 1 ≤ 2*k := by omega
          have hh2 : (c:ℝ) + 1 ≤ ((2*k:ℕ):ℝ) := by exact_mod_cast hh
          rw [hck] at hh2
          exact hh2
        rw [hu2, abs_of_nonneg (by linarith)]
        linarith
      · push_neg at hc
        have hc'' : 2*(k:ℝ) + 3 ≤ (c:ℝ) := by
          have hh : 2*k + 3 ≤ c := by omega
          have hh2 : ((2*k:ℕ):ℝ) + 3 ≤ (c:ℝ) := by exact_mod_cast hh
          rw [hck] at hh2
          linarith
        rw [hu2, abs_of_nonpos (by linarith)]
        linarith
    exact max_eq_left (by linarith)
  have hcoarse : ∑ c ∈ Finset.range (K + 1), max 0 (1 - |(K:ℝ) * t - (c:ℝ)|) * f (fun _ : Fin 1 => (c:ℝ)/(K:ℝ))
      = max 0 (1 - |(K:ℝ) * t - ((k:ℕ):ℝ)|) * f (fun _ : Fin 1 => ((k:ℕ):ℝ)/(K:ℝ))
        + max 0 (1 - |(K:ℝ) * t - ((k+1:ℕ):ℝ)|) * f (fun _ : Fin 1 => ((k+1:ℕ):ℝ)/(K:ℝ)) := by
    refine hprune2 (K+1) k (fun c => max 0 (1 - |(K:ℝ) * t - (c:ℝ)|) * f (fun _ : Fin 1 => (c:ℝ)/(K:ℝ))) (by omega) ?_
    intro c h1 h2
    simp only [hzeroC c h1 h2, zero_mul]
  have hfine : ∑ c ∈ Finset.range (2*K + 1), max 0 (1 - |((2*K:ℕ):ℝ) * t - (c:ℝ)|) * f (fun _ : Fin 1 => (c:ℝ)/((2*K:ℕ):ℝ))
      = max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k:ℕ):ℝ)|) * f (fun _ : Fin 1 => ((2*k:ℕ):ℝ)/((2*K:ℕ):ℝ))
        + max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k+1:ℕ):ℝ)|) * f (fun _ : Fin 1 => ((2*k+1:ℕ):ℝ)/((2*K:ℕ):ℝ))
        + max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k+2:ℕ):ℝ)|) * f (fun _ : Fin 1 => ((2*k+2:ℕ):ℝ)/((2*K:ℕ):ℝ)) := by
    refine hprune3 (2*K+1) (2*k) (fun c => max 0 (1 - |((2*K:ℕ):ℝ) * t - (c:ℝ)|) * f (fun _ : Fin 1 => (c:ℝ)/((2*K:ℕ):ℝ))) (by omega) ?_
    intro c h1 h2 h3
    simp only [hzeroF c h1 h2 h3, zero_mul]
  have hVzero : ∀ c : ℕ, c ≠ k →
      max (t - (c:ℝ)/(K:ℝ)) 0 - 2 * max (t - ((c:ℝ)+1/2)/(K:ℝ)) 0 + max (t - ((c:ℝ)+1)/(K:ℝ)) 0 = 0 := by
    intro c hc
    have hdiv1 : t - (c:ℝ)/(K:ℝ) = ((K:ℝ)*t - (c:ℝ))/(K:ℝ) := by field_simp
    have hdiv2 : t - ((c:ℝ)+1/2)/(K:ℝ) = ((K:ℝ)*t - ((c:ℝ)+1/2))/(K:ℝ) := by field_simp
    have hdiv3 : t - ((c:ℝ)+1)/(K:ℝ) = ((K:ℝ)*t - ((c:ℝ)+1))/(K:ℝ) := by field_simp
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · have h3 : (c:ℝ) + 1 ≤ (K:ℝ)*t := by
        have hh : (c:ℝ) + 1 ≤ (k:ℝ) := by
          have hh2 : c + 1 ≤ k := by omega
          exact_mod_cast hh2
        linarith
      have e1 : max (t - (c:ℝ)/(K:ℝ)) 0 = t - (c:ℝ)/(K:ℝ) := by
        rw [hdiv1]; exact max_eq_left (div_nonneg (by linarith) (le_of_lt hKpos))
      have e2 : max (t - ((c:ℝ)+1/2)/(K:ℝ)) 0 = t - ((c:ℝ)+1/2)/(K:ℝ) := by
        rw [hdiv2]; exact max_eq_left (div_nonneg (by linarith) (le_of_lt hKpos))
      have e3 : max (t - ((c:ℝ)+1)/(K:ℝ)) 0 = t - ((c:ℝ)+1)/(K:ℝ) := by
        rw [hdiv3]; exact max_eq_left (div_nonneg (by linarith) (le_of_lt hKpos))
      rw [e1, e2, e3]
      field_simp
      ring
    · have h3 : (K:ℝ)*t ≤ (c:ℝ) := by
        have hh : (k:ℝ) + 1 ≤ (c:ℝ) := by
          have hh2 : k + 1 ≤ c := by omega
          exact_mod_cast hh2
        linarith
      have e1 : max (t - (c:ℝ)/(K:ℝ)) 0 = 0 := by
        rw [hdiv1]; exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hKpos))
      have e2 : max (t - ((c:ℝ)+1/2)/(K:ℝ)) 0 = 0 := by
        rw [hdiv2]; exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hKpos))
      have e3 : max (t - ((c:ℝ)+1)/(K:ℝ)) 0 = 0 := by
        rw [hdiv3]; exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hKpos))
      rw [e1, e2, e3]
      ring
  have hsum1 : ∑ j ∈ Finset.range K,
        (2 * (f (gridVertex 1 (2*K) (fun _ : Fin 1 => 2*j+1)) - (f (gridVertex 1 K (fun _ : Fin 1 => j)) + f (gridVertex 1 K (fun _ : Fin 1 => j+1))) / 2) * (K:ℝ))
          * (max (t - (j:ℝ)/(K:ℝ)) 0 - 2 * max (t - ((j:ℝ)+1/2)/(K:ℝ)) 0 + max (t - ((j:ℝ)+1)/(K:ℝ)) 0)
      = (2 * (f (gridVertex 1 (2*K) (fun _ : Fin 1 => 2*k+1)) - (f (gridVertex 1 K (fun _ : Fin 1 => k)) + f (gridVertex 1 K (fun _ : Fin 1 => k+1))) / 2) * (K:ℝ))
          * (max (t - (k:ℝ)/(K:ℝ)) 0 - 2 * max (t - ((k:ℝ)+1/2)/(K:ℝ)) 0 + max (t - ((k:ℝ)+1)/(K:ℝ)) 0) := by
    refine hprune1 K k (fun j => (2 * (f (gridVertex 1 (2*K) (fun _ : Fin 1 => 2*j+1)) - (f (gridVertex 1 K (fun _ : Fin 1 => j)) + f (gridVertex 1 K (fun _ : Fin 1 => j+1))) / 2) * (K:ℝ))
          * (max (t - (j:ℝ)/(K:ℝ)) 0 - 2 * max (t - ((j:ℝ)+1/2)/(K:ℝ)) 0 + max (t - ((j:ℝ)+1)/(K:ℝ)) 0)) hkK ?_
    intro c h1
    simp only [hVzero c h1, mul_zero]
  rw [hcol (2*K), hcol K, hfine, hcoarse, hsum1, hvr K k, hvr K (k+1), hvr (2*K) (2*k+1)]
  have hq1 : ((2*k:ℕ):ℝ)/((2*K:ℕ):ℝ) = (k:ℝ)/(K:ℝ) := by rw [hck, hcK]; field_simp
  have hq3 : ((2*k+2:ℕ):ℝ)/((2*K:ℕ):ℝ) = ((k+1:ℕ):ℝ)/(K:ℝ) := by rw [hck2, hcK, hK1]; field_simp
  simp only [hq1, hq3]
  set f0 : ℝ := f (fun _ : Fin 1 => (k:ℝ)/(K:ℝ)) with hf0
  set f1 : ℝ := f (fun _ : Fin 1 => ((2*k+1:ℕ):ℝ)/((2*K:ℕ):ℝ)) with hf1
  set f2 : ℝ := f (fun _ : Fin 1 => ((k+1:ℕ):ℝ)/(K:ℝ)) with hf2
  have htK : t = ((k:ℝ) + u)/(K:ℝ) := by
    field_simp
    linarith
  have hT1 : t - (k:ℝ)/(K:ℝ) = u/(K:ℝ) := by rw [htK]; field_simp; ring
  have hT2 : t - ((k:ℝ)+1/2)/(K:ℝ) = (u - 1/2)/(K:ℝ) := by rw [htK]; field_simp; ring
  have hT3 : t - ((k:ℝ)+1)/(K:ℝ) = (u - 1)/(K:ℝ) := by rw [htK]; field_simp; ring
  rw [hT1, hT2, hT3]
  by_cases hcase : u ≤ 1/2
  · have e0 : max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k:ℕ):ℝ)|) = 1 - 2*u := by
      have harg : ((2*K:ℕ):ℝ) * t - ((2*k:ℕ):ℝ) = 2*u := by rw [hu2, hck]; ring
      rw [harg, abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    have e1 : max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k+1:ℕ):ℝ)|) = 2*u := by
      have harg : ((2*K:ℕ):ℝ) * t - ((2*k+1:ℕ):ℝ) = 2*u - 1 := by rw [hu2, hck1]; ring
      rw [harg, abs_of_nonpos (by linarith)]
      have h2 : 1 - -(2*u - 1) = 2*u := by ring
      rw [h2]
      exact max_eq_right (by linarith)
    have e2 : max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k+2:ℕ):ℝ)|) = 0 := by
      have harg : ((2*K:ℕ):ℝ) * t - ((2*k+2:ℕ):ℝ) = 2*u - 2 := by rw [hu2, hck2]; ring
      rw [harg, abs_of_nonpos (by linarith)]
      have h2 : 1 - -(2*u - 2) = 2*u - 1 := by ring
      rw [h2]
      exact max_eq_left (by linarith)
    have g0 : max 0 (1 - |(K:ℝ) * t - ((k:ℕ):ℝ)|) = 1 - u := by
      have harg : (K:ℝ) * t - ((k:ℕ):ℝ) = u := by rw [hu]; ring
      rw [harg, abs_of_nonneg hu0]
      exact max_eq_right (by linarith)
    have g1 : max 0 (1 - |(K:ℝ) * t - ((k+1:ℕ):ℝ)|) = u := by
      have harg : (K:ℝ) * t - ((k+1:ℕ):ℝ) = u - 1 := by rw [hu, hK1]; ring
      rw [harg, abs_of_nonpos (by linarith)]
      have h2 : 1 - -(u - 1) = u := by ring
      rw [h2]
      exact max_eq_right hu0
    have eT : max (u/(K:ℝ)) 0 - 2 * max ((u - 1/2)/(K:ℝ)) 0 + max ((u - 1)/(K:ℝ)) 0 = u/(K:ℝ) := by
      have h1 : max (u/(K:ℝ)) 0 = u/(K:ℝ) := max_eq_left (div_nonneg hu0 (le_of_lt hKpos))
      have h2 : max ((u - 1/2)/(K:ℝ)) 0 = 0 :=
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hKpos))
      have h3 : max ((u - 1)/(K:ℝ)) 0 = 0 :=
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hKpos))
      rw [h1, h2, h3]
      ring
    rw [e0, e1, e2, g0, g1, eT]
    field_simp
    ring
  · push_neg at hcase
    have e0 : max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k:ℕ):ℝ)|) = 0 := by
      have harg : ((2*K:ℕ):ℝ) * t - ((2*k:ℕ):ℝ) = 2*u := by rw [hu2, hck]; ring
      rw [harg, abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    have e1 : max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k+1:ℕ):ℝ)|) = 2 - 2*u := by
      have harg : ((2*K:ℕ):ℝ) * t - ((2*k+1:ℕ):ℝ) = 2*u - 1 := by rw [hu2, hck1]; ring
      rw [harg, abs_of_nonneg (by linarith)]
      have h2 : 1 - (2*u - 1) = 2 - 2*u := by ring
      rw [h2]
      exact max_eq_right (by linarith)
    have e2 : max 0 (1 - |((2*K:ℕ):ℝ) * t - ((2*k+2:ℕ):ℝ)|) = 2*u - 1 := by
      have harg : ((2*K:ℕ):ℝ) * t - ((2*k+2:ℕ):ℝ) = 2*u - 2 := by rw [hu2, hck2]; ring
      rw [harg, abs_of_nonpos (by linarith)]
      have h2 : 1 - -(2*u - 2) = 2*u - 1 := by ring
      rw [h2]
      exact max_eq_right (by linarith)
    have g0 : max 0 (1 - |(K:ℝ) * t - ((k:ℕ):ℝ)|) = 1 - u := by
      have harg : (K:ℝ) * t - ((k:ℕ):ℝ) = u := by rw [hu]; ring
      rw [harg, abs_of_nonneg hu0]
      exact max_eq_right (by linarith)
    have g1 : max 0 (1 - |(K:ℝ) * t - ((k+1:ℕ):ℝ)|) = u := by
      have harg : (K:ℝ) * t - ((k+1:ℕ):ℝ) = u - 1 := by rw [hu, hK1]; ring
      rw [harg, abs_of_nonpos (by linarith)]
      have h2 : 1 - -(u - 1) = u := by ring
      rw [h2]
      exact max_eq_right hu0
    have eT : max (u/(K:ℝ)) 0 - 2 * max ((u - 1/2)/(K:ℝ)) 0 + max ((u - 1)/(K:ℝ)) 0 = (1 - u)/(K:ℝ) := by
      have h1 : max (u/(K:ℝ)) 0 = u/(K:ℝ) := max_eq_left (div_nonneg hu0 (le_of_lt hKpos))
      have h2 : max ((u - 1/2)/(K:ℝ)) 0 = (u - 1/2)/(K:ℝ) :=
        max_eq_left (div_nonneg (by linarith) (le_of_lt hKpos))
      have h3 : max ((u - 1)/(K:ℝ)) 0 = 0 :=
        max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hKpos))
      rw [h1, h2, h3]
      field_simp
      ring
    rw [e0, e1, e2, g0, g1, eT]
    field_simp
    ring
  /- @proof-region region.target-node.session.a3336846556081ff end -/

end

end Statlib.Imported

