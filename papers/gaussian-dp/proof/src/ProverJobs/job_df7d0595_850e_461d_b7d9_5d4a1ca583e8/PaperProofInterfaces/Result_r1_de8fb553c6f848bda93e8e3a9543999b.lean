import Lean
import ProverJobs.job_paper_f6dbaf75542c4b518fe5cc1c627ed5b9.Vocabulary
import ProverJobs.job_paper_f6dbaf75542c4b518fe5cc1c627ed5b9.ProvedNodes
import ProverJobs.job_paper_f6dbaf75542c4b518fe5cc1c627ed5b9.Base

namespace PaperProofTasks.job_paper_f6dbaf75542c4b518fe5cc1c627ed5b9

open Filter Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_f6dbaf75542c4b518fe5cc1c627ed5b9
    (a b : ℝ) (hab : a ≤ b)
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hanti : ∀ n : ℕ, AntitoneOn (f n) (Set.Icc a b))
    (hpoint : ∀ x ∈ Set.Icc a b,
      Tendsto (fun n : ℕ => f n x) atTop (𝓝 (g x)))
    (hcont : ContinuousOn g (Set.Icc a b)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ x : ℝ, x ∈ Set.Icc a b → |f n x - g x| < ε
:= by
  /- @proof-region region.root.a8783ed75c14 begin -/
  intro ε hε
  by_cases hab_eq : a = b
  · subst b
    rcases (Metric.tendsto_atTop.mp
        (hpoint a (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))) ε hε with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hn x hx
    have hx_I := Set.mem_Icc.mp hx
    have hx_eq : x = a := le_antisymm hx_I.2 hx_I.1
    simpa [hx_eq, Real.dist_eq] using hN n hn
  · have hablt : a < b := lt_of_le_of_ne hab hab_eq
    have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
    have hunif : UniformContinuousOn g (Set.Icc a b) :=
      hcompact.uniformContinuousOn_of_continuous hcont
    rcases (Metric.uniformContinuousOn_iff.mp hunif) (ε / 2) (by linarith) with
      ⟨δ, hδpos, hδ⟩
    obtain ⟨m, hmgt⟩ := exists_nat_gt ((b - a) / δ)
    have hmpos_real : (0 : ℝ) < (m : ℝ) := by
      have hratio_nonneg : 0 ≤ (b - a) / δ :=
        div_nonneg (by linarith) (le_of_lt hδpos)
      exact lt_of_le_of_lt hratio_nonneg hmgt
    have hmpos : 0 < m := by exact_mod_cast hmpos_real
    let h : ℝ := (b - a) / (m : ℝ)
    have hhpos : 0 < h := by
      dsimp [h]
      exact div_pos (by linarith) hmpos_real
    have hhlt : h < δ := by
      dsimp [h]
      rw [div_lt_iff₀ hmpos_real]
      have hmul : b - a < (m : ℝ) * δ := (div_lt_iff₀ hδpos).mp hmgt
      linarith [mul_comm (m : ℝ) δ]
    have hmh : (m : ℝ) * h = b - a := by
      dsimp [h]
      exact mul_div_cancel₀ (b - a) hmpos_real.ne'
    let xi : ℕ → ℝ := fun i => a + (i : ℝ) * h
    have hxi0 : xi 0 = a := by simp [xi]
    have hxim : xi m = b := by
      dsimp [xi]
      rw [hmh]
      ring
    have hxi_mem : ∀ i : ℕ, i ≤ m → xi i ∈ Set.Icc a b := by
      intro i hi
      rw [Set.mem_Icc]
      constructor
      · dsimp [xi]
        have hnonneg : 0 ≤ (i : ℝ) * h :=
          mul_nonneg (Nat.cast_nonneg i) (le_of_lt hhpos)
        linarith
      · have hiR : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
        have hmul : (i : ℝ) * h ≤ (m : ℝ) * h :=
          mul_le_mul_of_nonneg_right hiR (le_of_lt hhpos)
        dsimp [xi]
        linarith
    have hconv : ∀ i ≤ m,
        ∃ Ni : ℕ, ∀ n ≥ Ni,
          |f n (xi i) - g (xi i)| < ε / 2 := by
      intro i hi
      rcases (Metric.tendsto_atTop.mp (hpoint (xi i) (hxi_mem i hi)))
          (ε / 2) (by linarith) with ⟨Ni, hNi⟩
      refine ⟨Ni, ?_⟩
      intro n hn
      simpa [Real.dist_eq] using hNi n hn
    classical
    let bound : ℕ → ℕ := fun i =>
      if hi : i ≤ m then Classical.choose (hconv i hi) else 0
    let N : ℕ := Finset.sum (Finset.range (m + 1)) bound
    refine ⟨N, ?_⟩
    intro n hn x hx
    have hbound_le_N : ∀ i ≤ m, bound i ≤ N := by
      intro i hi
      have himem : i ∈ Finset.range (m + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      have hsum := Finset.single_le_sum
        (fun j _ => Nat.zero_le (bound j)) himem
      simpa [N] using hsum
    have hpoint_bound : ∀ j ≤ m, ∀ k ≥ N,
        |f k (xi j) - g (xi j)| < ε / 2 := by
      intro j hj k hk
      have hbound_le : bound j ≤ k := le_trans (hbound_le_N j hj) hk
      have hbound_spec : ∀ k ≥ bound j,
          |f k (xi j) - g (xi j)| < ε / 2 := by
        dsimp [bound]
        rw [dif_pos hj]
        exact Classical.choose_spec (hconv j hj)
      exact hbound_spec k hbound_le
    have hxI := Set.mem_Icc.mp hx
    have hcover : ∃ i : ℕ, i < m ∧ xi i ≤ x ∧ x ≤ xi (i + 1) := by
      have hex : ∃ i, x ≤ xi (i + 1) := by
        refine ⟨m - 1, ?_⟩
        rw [Nat.sub_add_cancel hmpos, hxim]
        exact hxI.2
      let i := Nat.find hex
      have hiP : x ≤ xi (i + 1) := Nat.find_spec hex
      have hw : x ≤ xi ((m - 1) + 1) := by
        rw [Nat.sub_add_cancel hmpos, hxim]
        exact hxI.2
      have hile : i ≤ m - 1 := Nat.find_min' hex hw
      have him : i < m := by omega
      have hleft : xi i ≤ x := by
        by_cases hi0 : i = 0
        · rw [hi0]
          simpa [xi] using hxI.1
        · have hnot : ¬ x ≤ xi ((i - 1) + 1) := by
            apply Nat.find_min hex
            show i - 1 < Nat.find hex
            dsimp [i]
            omega
          have hidx : i - 1 + 1 = i := by omega
          rw [hidx] at hnot
          exact le_of_lt (lt_of_not_ge hnot)
      exact ⟨i, him, hleft, hiP⟩
    obtain ⟨i, him, hxi_le_x, hx_le_next⟩ := hcover
    have hi_le_m : i ≤ m := le_of_lt him
    have hisucc_le_m : i + 1 ≤ m := Nat.succ_le_of_lt him
    have hxi_mem_i : xi i ∈ Set.Icc a b := hxi_mem i hi_le_m
    have hxi_mem_next : xi (i + 1) ∈ Set.Icc a b :=
      hxi_mem (i + 1) hisucc_le_m
    have hstep : xi (i + 1) = xi i + h := by
      dsimp [xi]
      push_cast
      ring
    have hdist_i : |xi i - x| < δ := by
      have hnonpos : xi i - x ≤ 0 := by linarith
      have hle : x - xi i ≤ h := by linarith
      rw [abs_of_nonpos hnonpos]
      linarith
    have hdist_next : |xi (i + 1) - x| < δ := by
      have hnonneg : 0 ≤ xi (i + 1) - x := by linarith
      have hle : xi (i + 1) - x ≤ h := by linarith
      rw [abs_of_nonneg hnonneg]
      linarith
    have hg_i : |g (xi i) - g x| < ε / 2 := by
      have hd : dist (xi i) x < δ := by
        rwa [Real.dist_eq]
      have hg := hδ (xi i) hxi_mem_i x hx hd
      simpa [Real.dist_eq] using hg
    have hg_next : |g (xi (i + 1)) - g x| < ε / 2 := by
      have hd : dist (xi (i + 1)) x < δ := by
        rwa [Real.dist_eq]
      have hg := hδ (xi (i + 1)) hxi_mem_next x hx hd
      simpa [Real.dist_eq] using hg
    have hf_i : |f n (xi i) - g (xi i)| < ε / 2 :=
      hpoint_bound i hi_le_m n hn
    have hf_next : |f n (xi (i + 1)) - g (xi (i + 1))| < ε / 2 :=
      hpoint_bound (i + 1) hisucc_le_m n hn
    have hmono_left : f n x ≤ f n (xi i) :=
      (hanti n) hxi_mem_i hx hxi_le_x
    have hmono_right : f n (xi (i + 1)) ≤ f n x :=
      (hanti n) hx hxi_mem_next hx_le_next
    have hup_mesh : f n (xi i) - g x < ε := by
      have hfi := (abs_lt.mp hf_i).2
      have hgi := (abs_lt.mp hg_i).2
      linarith
    have hlow_mesh : -ε < f n (xi (i + 1)) - g x := by
      have hfn := (abs_lt.mp hf_next).1
      have hgn := (abs_lt.mp hg_next).1
      linarith
    have hup : f n x - g x < ε := by linarith
    have hlow : -ε < f n x - g x := by linarith
    rw [abs_lt]
    exact ⟨hlow, hup⟩
  /- @proof-region region.root.a8783ed75c14 end -/

end Statlib.Imported

