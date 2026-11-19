import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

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
theorem statopia_math_node_3761079257_fbd58149 : ∀ (d K : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K),
    
    (∀ x : Fin d → ℝ, x ∈ LNN.cube d → ∀ τ : Fin d → ℕ, (∀ j, τ j ≤ K) →
        0 ≤ LNN.gridWeight d K τ x ∧ LNN.gridWeight d K τ x ≤ 1) ∧
    (∀ x : Fin d → ℝ, x ∈ LNN.cube d →
        (∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)),
          LNN.gridWeight d K τ x) = 1) ∧
    
    (∀ x : Fin d → ℝ, x ∈ LNN.cube d → ∀ τ : Fin d → ℕ, (∀ j, τ j ≤ K) →
        LNN.gridWeight d K τ x ≠ 0 →
        (∀ j, |x j - (τ j : ℝ) / (K : ℝ)| < 1 / (K : ℝ)) ∧
          ‖x - LNN.gridVertex d K τ‖ < 1 / (K : ℝ)) ∧
    
    
    (∀ k : Fin d → ℕ, (∀ j, k j ≤ K - 1) → ∀ x : Fin d → ℝ, x ∈ LNN.gridCell d K k →
        (∀ τ : Fin d → ℕ, (∀ j, τ j ≤ K) → LNN.gridWeight d K τ x ≠ 0 →
          ∃ ν ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2), τ = k + ν) ∧
        (∑ ν ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2),
          LNN.gridWeight d K (k + ν) x) = 1 ∧
        (∀ ν ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2),
          LNN.gridWeight d K (k + ν) x ≠ 0 →
          ‖x - LNN.gridVertex d K (k + ν)‖ ≤ 1 / (K : ℝ))) := by
  /- @proof-region region.target-node.session.0c6ffca61f03e79a begin -/
  intro d K hd hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hpsi_nn : ∀ t : ℝ, 0 ≤ psi t := fun t => le_max_left 0 (1 - |t|)
  have hpsi_le : ∀ t : ℝ, psi t ≤ 1 := fun t => max_le zero_le_one (by linarith [abs_nonneg t])
  have hpsi_zero : ∀ t : ℝ, psi t = 0 ↔ 1 ≤ |t| := by
    intro t
    have key : psi t ≤ 0 ↔ 1 ≤ |t| := by
      rw [psi, max_le_iff]
      exact ⟨fun h => by linarith [h.2], fun h => ⟨le_refl 0, by linarith⟩⟩
    exact ⟨fun h => key.mp (le_of_eq h), fun h => le_antisymm (key.mpr h) (hpsi_nn t)⟩
  have hpsi_pos : ∀ t : ℝ, 0 < psi t ↔ |t| < 1 := by
    intro t
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have h0 : psi t = 0 := (hpsi_zero t).mpr hc
      linarith
    · intro h
      have h1 : 0 < 1 - |t| := by linarith
      exact lt_of_lt_of_le h1 (le_max_right 0 (1 - |t|))
  have hprod_le_one : ∀ (n : ℕ) (f : Fin n → ℝ), (∀ j, 0 ≤ f j) → (∀ j, f j ≤ 1) →
      ∏ j, f j ≤ 1 := by
    intro n
    induction n with
    | zero => intro f _ _; simp
    | succ n ih =>
      intro f h0 h1
      rw [Fin.prod_univ_succ]
      have hrest : ∏ i : Fin n, f i.succ ≤ 1 := ih (fun i => f i.succ) (fun i => h0 _) (fun i => h1 _)
      have hrest0 : 0 ≤ ∏ i : Fin n, f i.succ := Finset.prod_nonneg (fun i _ => h0 _)
      calc f 0 * ∏ i : Fin n, f i.succ ≤ 1 * 1 := mul_le_mul (h1 0) hrest hrest0 zero_le_one
        _ = 1 := by norm_num
  have h1d : ∀ t : ℝ, 0 ≤ t → t ≤ (K : ℝ) →
      ∑ j ∈ Finset.range (K + 1), psi (t - (j : ℝ)) = 1 := by
    intro t ht0 htK
    obtain ⟨m, hmle, hmlt⟩ : ∃ m : ℕ, (m : ℝ) ≤ t ∧ t < (m : ℝ) + 1 :=
      ⟨⌊t⌋₊, Nat.floor_le ht0, Nat.lt_floor_add_one t⟩
    have hmK : m ≤ K := by
      have h : (m : ℝ) ≤ (K : ℝ) := le_trans hmle htK
      exact_mod_cast h
    rcases lt_or_eq_of_le hmK with hlt | heq
    · have hmem_sub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (K + 1) := by
        intro a ha
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_range]
        rcases ha with rfl | rfl <;> omega
      have hzero : ∀ a ∈ Finset.range (K + 1), a ∉ ({m, m + 1} : Finset ℕ) →
          psi (t - (a : ℝ)) = 0 := by
        intro a ha hnot
        rw [Finset.mem_range] at ha
        have ham : a ≠ m := fun h => hnot (by simp [h])
        have ham1 : a ≠ m + 1 := fun h => hnot (by simp [h])
        refine (hpsi_zero _).mpr ?_
        rcases lt_or_gt_of_ne ham with hcase | hcase
        · have hcast : (a : ℝ) + 1 ≤ (m : ℝ) := by
            have h : a + 1 ≤ m := hcase
            exact_mod_cast h
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - (a : ℝ))]
          linarith
        · have h2 : m + 2 ≤ a := by omega
          have hcast : (m : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast h2
          rw [abs_of_nonpos (by linarith : t - (a : ℝ) ≤ 0)]
          linarith
      have hval0 : psi (t - (m : ℝ)) = 1 - (t - (m : ℝ)) := by
        rw [psi, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - (m : ℝ))]
        exact max_eq_right (by linarith)
      have hval1 : psi (t - ((m + 1 : ℕ) : ℝ)) = 1 - (((m + 1 : ℕ) : ℝ) - t) := by
        have hneg : t - ((m + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith
        have hpos : (0 : ℝ) ≤ 1 - -(t - ((m + 1 : ℕ) : ℝ)) := by push_cast; linarith
        rw [psi, abs_of_neg hneg, max_eq_right hpos]
        ring
      have hpair : ∑ a ∈ ({m, m + 1} : Finset ℕ), psi (t - (a : ℝ))
          = psi (t - (m : ℝ)) + psi (t - ((m + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
      have hfin : psi (t - (m : ℝ)) + psi (t - ((m + 1 : ℕ) : ℝ)) = 1 := by
        rw [hval0, hval1]
        push_cast
        ring
      calc ∑ a ∈ Finset.range (K + 1), psi (t - (a : ℝ))
          = ∑ a ∈ ({m, m + 1} : Finset ℕ), psi (t - (a : ℝ)) :=
            (Finset.sum_subset hmem_sub hzero).symm
        _ = psi (t - (m : ℝ)) + psi (t - ((m + 1 : ℕ) : ℝ)) := hpair
        _ = 1 := hfin
    · have htK' : t = (K : ℝ) := by
        have h1 : (K : ℝ) ≤ t := by rw [← heq]; exact hmle
        linarith
      have hsub_single : ({K} : Finset ℕ) ⊆ Finset.range (K + 1) := by
        intro a ha
        rw [Finset.mem_singleton] at ha
        rw [ha, Finset.mem_range]
        omega
      have hzeroK : ∀ a ∈ Finset.range (K + 1), a ∉ ({K} : Finset ℕ) →
          psi (t - (a : ℝ)) = 0 := by
        intro a ha hnot
        rw [Finset.mem_range] at ha
        have hane : a ≠ K := fun h => hnot (by simp [h])
        have hcast : (a : ℝ) + 1 ≤ (K : ℝ) := by
          have h : a + 1 ≤ K := by omega
          exact_mod_cast h
        refine (hpsi_zero _).mpr ?_
        rw [htK', abs_of_nonneg (by linarith : (0 : ℝ) ≤ (K : ℝ) - (a : ℝ))]
        linarith
      calc ∑ a ∈ Finset.range (K + 1), psi (t - (a : ℝ))
          = psi (t - (K : ℝ)) := by
            rw [← Finset.sum_subset hsub_single hzeroK, Finset.sum_singleton]
        _ = 1 := by
            rw [htK', sub_self]
            norm_num [psi]
  have hsum1 : ∀ x : Fin d → ℝ, x ∈ LNN.cube d →
      (∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)),
        LNN.gridWeight d K τ x) = 1 := by
    intro x hx
    have hxI : ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      have h := hx
      rw [LNN.cube, Set.mem_pi] at h
      exact h j (Set.mem_univ j)
    have hfac : (∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)),
          LNN.gridWeight d K τ x)
        = ∏ j : Fin d, ∑ a ∈ Finset.range (K + 1), psi ((K : ℝ) * x j - (a : ℝ)) := by
      simp only [LNN.gridWeight]
      exact Finset.sum_prod_piFinset (Finset.range (K + 1))
        (fun j a => psi ((K : ℝ) * x j - (a : ℝ)))
    rw [hfac]
    apply Finset.prod_eq_one
    intro j _
    have h0 : (0 : ℝ) ≤ (K : ℝ) * x j :=
      mul_nonneg (le_of_lt hKpos) (Set.mem_Icc.mp (hxI j)).1
    have h1 : (K : ℝ) * x j ≤ (K : ℝ) := by
      have h := (Set.mem_Icc.mp (hxI j)).2
      nlinarith [hKpos]
    exact h1d ((K : ℝ) * x j) h0 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx τ hτ
    simp only [LNN.gridWeight]
    exact ⟨Finset.prod_nonneg (fun j _ => hpsi_nn _),
      hprod_le_one d (fun j => psi ((K : ℝ) * x j - (τ j : ℝ))) (fun j => hpsi_nn _)
        (fun j => hpsi_le _)⟩
  · exact hsum1
  · intro x hx τ hτ hne
    have hfac : ∀ j : Fin d, psi ((K : ℝ) * x j - (τ j : ℝ)) ≠ 0 := by
      intro j h0
      apply hne
      simp only [LNN.gridWeight]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    have hpt : ∀ j : Fin d, |x j - (τ j : ℝ) / (K : ℝ)| < 1 / (K : ℝ) := by
      intro j
      have hp : |(K : ℝ) * x j - (τ j : ℝ)| < 1 :=
        (hpsi_pos ((K : ℝ) * x j - (τ j : ℝ))).mp
          (lt_of_le_of_ne (hpsi_nn _) (Ne.symm (hfac j)))
      have hKm : (K : ℝ) * (x j - (τ j : ℝ) / (K : ℝ)) = (K : ℝ) * x j - (τ j : ℝ) := by
        field_simp
      have habs : (K : ℝ) * |x j - (τ j : ℝ) / (K : ℝ)| = |(K : ℝ) * x j - (τ j : ℝ)| := by
        rw [← hKm, abs_mul, abs_of_pos hKpos]
      have h4 : |x j - (τ j : ℝ) / (K : ℝ)| * (K : ℝ) < 1 := by linarith
      rw [show |x j - (τ j : ℝ) / (K : ℝ)|
            = (|x j - (τ j : ℝ) / (K : ℝ)| * (K : ℝ)) / (K : ℝ) from by
          rw [mul_div_assoc, div_self hKne, mul_one]]
      exact div_lt_div_of_pos_right h4 hKpos
    refine ⟨hpt, ?_⟩
    have hpos : (0 : ℝ) < 1 / (K : ℝ) := div_pos one_pos hKpos
    rw [pi_norm_lt_iff hpos]
    intro j
    have hv : (x - LNN.gridVertex d K τ) j = x j - (τ j : ℝ) / (K : ℝ) := by
      simp [LNN.gridVertex]
    rw [hv, Real.norm_eq_abs]
    exact hpt j
  · intro k hk x hxcell
    have hcell : ∀ j : Fin d, (k j : ℝ) / (K : ℝ) ≤ x j ∧
        (x j < ((k j : ℝ) + 1) / (K : ℝ) ∨ (k j = K - 1 ∧ x j ≤ 1)) := hxcell
    have hk_le : ∀ j : Fin d, k j + 1 ≤ K := by
      intro j
      have := hk j
      omega
    have hKx_lo : ∀ j : Fin d, (k j : ℝ) ≤ (K : ℝ) * x j := by
      intro j
      have h3 := (hcell j).1
      have hmul : ((k j : ℝ) / (K : ℝ)) * (K : ℝ) ≤ x j * (K : ℝ) :=
        mul_le_mul_of_nonneg_right h3 (le_of_lt hKpos)
      have hdiv : ((k j : ℝ) / (K : ℝ)) * (K : ℝ) = (k j : ℝ) := div_mul_cancel₀ _ hKne
      linarith
    have hxj_le : ∀ j : Fin d, x j ≤ ((k j : ℝ) + 1) / (K : ℝ) := by
      intro j
      rcases (hcell j).2 with h | ⟨hk_eq, hle1⟩
      · linarith
      · have hcast : (k j : ℝ) = (K : ℝ) - 1 := by
          rw [hk_eq, Nat.cast_sub hK, Nat.cast_one]
        have hnum : ((k j : ℝ) + 1) = (K : ℝ) := by rw [hcast]; ring
        rw [hnum, div_self hKne]
        exact hle1
    have hKx_hi : ∀ j : Fin d, (K : ℝ) * x j ≤ ((k j : ℝ) + 1) := by
      intro j
      have hmul : x j * (K : ℝ) ≤ (((k j : ℝ) + 1) / (K : ℝ)) * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (hxj_le j) (le_of_lt hKpos)
      have hdiv : (((k j : ℝ) + 1) / (K : ℝ)) * (K : ℝ) = ((k j : ℝ) + 1) :=
        div_mul_cancel₀ _ hKne
      linarith
    have hxcube : x ∈ LNN.cube d := by
      rw [LNN.cube, Set.mem_pi]
      intro j _
      rw [Set.mem_Icc]
      constructor
      · have h1 := (hcell j).1
        have h3 : (0 : ℝ) ≤ (k j : ℝ) / (K : ℝ) :=
          div_nonneg (by positivity) (le_of_lt hKpos)
        linarith
      · have hk1 : ((k j : ℝ) + 1) ≤ (K : ℝ) := by
          have h := hk_le j
          have hc : ((k j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
          push_cast at hc
          linarith
        have hKx : (K : ℝ) * x j ≤ (K : ℝ) := by linarith [hKx_hi j]
        nlinarith [hKpos]
    have hsupp : ∀ τ : Fin d → ℕ, (∀ j, τ j ≤ K) → LNN.gridWeight d K τ x ≠ 0 →
        ∃ ν ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2), τ = k + ν := by
      intro τ hτ hne
      have hfac : ∀ j : Fin d, psi ((K : ℝ) * x j - (τ j : ℝ)) ≠ 0 := by
        intro j h0
        apply hne
        simp only [LNN.gridWeight]
        exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      have hnear : ∀ j : Fin d, |(K : ℝ) * x j - (τ j : ℝ)| < 1 := by
        intro j
        exact (hpsi_pos ((K : ℝ) * x j - (τ j : ℝ))).mp
          (lt_of_le_of_ne (hpsi_nn _) (Ne.symm (hfac j)))
      have hle : ∀ j : Fin d, k j ≤ τ j := by
        intro j
        have hgt : (k j : ℝ) - 1 < (τ j : ℝ) := by
          linarith [(abs_lt.mp (hnear j)).2, hKx_lo j]
        by_contra hc
        push_neg at hc
        have hc' : τ j + 1 ≤ k j := hc
        have hcast : ((τ j + 1 : ℕ) : ℝ) ≤ (k j : ℝ) := by exact_mod_cast hc'
        push_cast at hcast
        linarith
      have hle' : ∀ j : Fin d, τ j ≤ k j + 1 := by
        intro j
        have hlt : (τ j : ℝ) < ((k j + 2 : ℕ) : ℝ) := by
          have h1 := (abs_lt.mp (hnear j)).1
          have h2 := hKx_hi j
          push_cast
          linarith
        have h2 : τ j < k j + 2 := by exact_mod_cast hlt
        omega
      refine ⟨fun j => τ j - k j, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_range]
        have h1 := hle j
        have h2 := hle' j
        omega
      · funext j
        simp only [Pi.add_apply]
        have h1 := hle j
        omega
    refine ⟨hsupp, ?_, ?_⟩
    · have hone : ∀ j : Fin d,
          (∑ a ∈ Finset.range 2, psi ((K : ℝ) * x j - ((k j + a : ℕ) : ℝ))) = 1 := by
        intro j
        have hA0 : (0 : ℝ) ≤ (K : ℝ) * x j - (k j : ℝ) := by linarith [hKx_lo j]
        have hA1 : (K : ℝ) * x j - (k j : ℝ) ≤ 1 := by linarith [hKx_hi j]
        rw [Finset.sum_range_succ]
        rw [Finset.sum_range_one]
        have e0 : ((k j + 0 : ℕ) : ℝ) = (k j : ℝ) := by push_cast; ring
        have e1 : ((k j + 1 : ℕ) : ℝ) = (k j : ℝ) + 1 := by push_cast; ring
        rw [e0, e1]
        have v0 : psi ((K : ℝ) * x j - (k j : ℝ)) = 1 - ((K : ℝ) * x j - (k j : ℝ)) := by
          rw [psi, abs_of_nonneg hA0]
          exact max_eq_right (by linarith)
        have v1 : psi ((K : ℝ) * x j - ((k j : ℝ) + 1)) = (K : ℝ) * x j - (k j : ℝ) := by
          have hneg : (K : ℝ) * x j - ((k j : ℝ) + 1) ≤ 0 := by linarith
          have hmax : (0 : ℝ) ≤ 1 - -((K : ℝ) * x j - ((k j : ℝ) + 1)) := by linarith
          rw [psi, abs_of_nonpos hneg, max_eq_right hmax]
          ring
        rw [v0, v1]
        ring
      have hfac2 : (∑ ν ∈ Fintype.piFinset (fun _ : Fin d => Finset.range 2),
            LNN.gridWeight d K (k + ν) x)
          = ∏ j : Fin d, ∑ a ∈ Finset.range 2,
              psi ((K : ℝ) * x j - ((k j + a : ℕ) : ℝ)) := by
        simp only [LNN.gridWeight, Pi.add_apply]
        exact Finset.sum_prod_piFinset (Finset.range 2)
          (fun j a => psi ((K : ℝ) * x j - ((k j + a : ℕ) : ℝ)))
      rw [hfac2]
      apply Finset.prod_eq_one
      intro j _
      exact hone j
    · intro ν hν _
      have hεpos : (0 : ℝ) < 1 / (K : ℝ) := div_pos one_pos hKpos
      refine le_of_forall_pos_lt_add (fun ε hε => ?_)
      have hpos2 : (0 : ℝ) < 1 / (K : ℝ) + ε := by linarith
      rw [pi_norm_lt_iff hpos2]
      intro j
      have hνj : ν j ≤ 1 := by
        have h2 := hν
        rw [Fintype.mem_piFinset] at h2
        have h3 := h2 j
        rw [Finset.mem_range] at h3
        omega
      have hv : (x - LNN.gridVertex d K (k + ν)) j
          = x j - ((k j + ν j : ℕ) : ℝ) / (K : ℝ) := by
        simp [LNN.gridVertex, Pi.add_apply]
      rw [hv, Real.norm_eq_abs]
      have hcast : ((k j + ν j : ℕ) : ℝ) = (k j : ℝ) + (ν j : ℝ) := by push_cast; ring
      have hid : ((k j : ℝ) + 1) / (K : ℝ) - (k j : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
        rw [← sub_div, show (k j : ℝ) + 1 - (k j : ℝ) = 1 by ring]
      have hbound : |x j - ((k j : ℝ) + (ν j : ℝ)) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
        have hc0 : |x j - (k j : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
          have hnn : (0 : ℝ) ≤ x j - (k j : ℝ) / (K : ℝ) := by linarith [(hcell j).1]
          rw [abs_of_nonneg hnn]
          linarith [hxj_le j, hid]
        have hc1 : |x j - ((k j : ℝ) + 1) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
          have hnp : x j - ((k j : ℝ) + 1) / (K : ℝ) ≤ 0 := by linarith [hxj_le j]
          rw [abs_of_nonpos hnp]
          linarith [(hcell j).1, hid]
        rcases (show ν j = 0 ∨ ν j = 1 by omega) with h0 | h1
        · rw [h0]
          simp only [Nat.cast_zero, add_zero]
          exact hc0
        · rw [h1]
          simp only [Nat.cast_one]
          exact hc1
      rw [hcast]
      linarith
  /- @proof-region region.target-node.session.0c6ffca61f03e79a end -/

end Statlib.Imported

