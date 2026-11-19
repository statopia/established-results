import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1028602568_a23be8ac_f8b719c5
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1317973078_b51fff63_8f74ddaf
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1473930285_81eec7d7_94e9f955
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3090801207_12b25601_75db920d
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3173013762_bd8dc6eb_d2b94c6c
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3492451661_41f598e4_92fa4217

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0






run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_252593682_92220724 : ∀ (d : ℕ) (hd : 0 < d) (K : ℕ) (hK : 2 ≤ K) (u : ℕ) (hu : 1 ≤ u)
    (b : ℕ) (hb : 1 ≤ b) (M : ℕ) (hM : 1 ≤ M) (alpha : Fin d → ℕ)
    (halpha_low : d + 1 ≤ miSum alpha),
    let m : ℕ := Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))
    let D0 : ℕ := m * (M + b) + 2
    let Cstar : ℝ := (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
      (6 * Real.sqrt (2 * Real.exp 1)) ^ m
    let hscale : ℝ := 1 / (K : ℝ)
    let r : ℕ := miSum alpha
    ∀ (a : {τ : Fin d → ℕ // τ ∈ vertIdx K d} → ℝ), (∀ τ, |a τ| ≤ 1) →
    ∀ (Nf : {τ : Fin d → ℕ // τ ∈ vertIdx K d} → Net d D0),
      (∀ τ, (Nf τ).width ≤ 10 * (d + u) * 2 ^ d) →
      (∀ τ, (Nf τ).rho ≤ Cstar * |a τ| * hscale ^ (r - 1)) →
      (∀ (τ : {τ : Fin d → ℕ // τ ∈ vertIdx K d}) (x : Fin d → ℝ),
        x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
        |(Nf τ).eval x - a τ * Psi K τ.1 x * miPow (x - xGrid K τ.1) alpha| ≤
          |a τ| * hscale ^ r * (2 : ℝ) ^ (-(2 * (M : ℤ)))) →
      (∀ (τ : {τ : Fin d → ℕ // τ ∈ vertIdx K d}) (x : Fin d → ℝ),
        x ∈ Set.Icc (0 : Fin d → ℝ) 1 → Psi K τ.1 x = 0 → (Nf τ).eval x = 0) →
      ∃ (D : ℕ) (N : Net d D),
        D ≤ (K + 1) ^ d * (m * (M + b) + 4) ∧
        (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
          N.eval x = ∑ τ ∈ (vertIdx K d).attach, (Nf τ).eval x) ∧
        N.width ≤ 10 * (d + u) * 2 ^ d + d + 1 ∧
        N.rho ≤ Real.exp (Cstar * (3 / 2 : ℝ) ^ d) := by
  /- @proof-region region.target-node.session.8ef4451e34bafae1 begin -/
  intro d hd K hK u hu b hb M hM alpha halpha_low m D0 Cstar hscale r
  intro a ha Nf hw hrho herr hvan
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hspos : (0 : ℝ) < hscale := by
    show (0 : ℝ) < 1 / (K : ℝ)
    exact div_pos one_pos hKpos
  have hsle1 : hscale ≤ 1 := by
    show 1 / (K : ℝ) ≤ 1
    rw [div_le_one hKpos]
    exact_mod_cast (by omega : 1 ≤ K)
  have hsle2 : hscale ≤ 1 / 2 := by
    show 1 / (K : ℝ) ≤ 1 / 2
    exact one_div_le_one_div_of_le (by norm_num) hK2
  have hdr : d ≤ r - 1 := by
    show d ≤ miSum alpha - 1
    omega
  have hpow : hscale ^ (r - 1) ≤ hscale ^ d := pow_le_pow_of_le_one hspos.le hsle1 hdr
  have hCeq : Cstar = (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
      (6 * Real.sqrt (2 * Real.exp 1)) ^ Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)) := rfl
  have hC : (0 : ℝ) ≤ Cstar := by
    rw [hCeq]
    positivity
  have hterm : ∀ tau ∈ (vertIdx K d).attach, Cstar * |a tau| * hscale ^ (r - 1)
      ≤ Cstar * (1 * hscale ^ d) := by
    intro tau _
    have hmul : |a tau| * hscale ^ (r - 1) ≤ 1 * hscale ^ d :=
      mul_le_mul (ha tau) hpow (pow_nonneg hspos.le _) zero_le_one
    calc Cstar * |a tau| * hscale ^ (r - 1)
        = Cstar * (|a tau| * hscale ^ (r - 1)) := by ring
      _ ≤ Cstar * (1 * hscale ^ d) := mul_le_mul_of_nonneg_left hmul hC
  have hcard_nat : (vertIdx K d).card = (K + 1) ^ d := by
    unfold vertIdx
    rw [Fintype.card_piFinset]
    simp
  have hcard : ((vertIdx K d).attach.card : ℝ) = ((K : ℝ) + 1) ^ d := by
    rw [Finset.card_attach, hcard_nat]
    push_cast
    ring
  have hr2 : 2 ≤ r := by
    show 2 ≤ miSum alpha
    omega
  have hsum_le : (∑ tau ∈ (vertIdx K d).attach, Cstar * |a tau| * hscale ^ (r - 1))
      ≤ Cstar * (3 / 2 : ℝ) ^ d := by
    have h1 : (∑ tau ∈ (vertIdx K d).attach, Cstar * |a tau| * hscale ^ (r - 1))
        ≤ ∑ _tau ∈ (vertIdx K d).attach, Cstar * (1 * hscale ^ d) :=
      Finset.sum_le_sum hterm
    have h2 : (∑ _tau ∈ (vertIdx K d).attach, Cstar * (1 * hscale ^ d))
        = ((vertIdx K d).attach.card : ℝ) * (Cstar * (1 * hscale ^ d)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ((vertIdx K d).attach.card : ℝ) * (Cstar * (1 * hscale ^ d))
        = ((K : ℝ) + 1) ^ d * (Cstar * hscale ^ d) := by
      rw [hcard]
      ring
    have hone : ((K : ℝ) + 1) * hscale = 1 + hscale := by
      show ((K : ℝ) + 1) * (1 / (K : ℝ)) = 1 + 1 / (K : ℝ)
      field_simp
    have hbase : ((K : ℝ) + 1) * hscale ≤ 3 / 2 := by
      rw [hone]
      linarith
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
    have hstep : ∀ n : ℕ, (((K : ℝ) + 1) * hscale) ^ n ≤ (3 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hbase (mul_pos hK1 hspos).le (pow_nonneg (by norm_num) n)
    have hkey : ((K : ℝ) + 1) ^ d * hscale ^ d ≤ (3 / 2 : ℝ) ^ d := by
      rw [← mul_pow]
      exact hstep d
    have h4 : ((K : ℝ) + 1) ^ d * (Cstar * hscale ^ d)
        = Cstar * (((K : ℝ) + 1) ^ d * hscale ^ d) := by ring
    calc (∑ tau ∈ (vertIdx K d).attach, Cstar * |a tau| * hscale ^ (r - 1))
        ≤ ∑ _tau ∈ (vertIdx K d).attach, Cstar * (1 * hscale ^ d) := h1
      _ = ((vertIdx K d).attach.card : ℝ) * (Cstar * (1 * hscale ^ d)) := h2
      _ = ((K : ℝ) + 1) ^ d * (Cstar * hscale ^ d) := h3
      _ = Cstar * (((K : ℝ) + 1) ^ d * hscale ^ d) := h4
      _ ≤ Cstar * (3 / 2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hkey hC
  have hmarg : ∀ (x : Fin d → ℝ), x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ (R : Finset {v : Fin d → ℕ // v ∈ vertIdx K d}),
        |∑ τ ∈ R, (Nf τ).eval x| ≤ 3 / 8 :=
    statopia_math_node_1028602568_a23be8ac d hd K hK M hM alpha halpha_low a ha
      (fun τ x => (Nf τ).eval x) herr hvan
  have hattach_card : (vertIdx K d).attach.card = (K + 1) ^ d := by
    rw [Finset.card_attach, hcard_nat]
  have hGam : ∀ τ : {v : Fin d → ℕ // v ∈ vertIdx K d},
      0 ≤ Cstar * |a τ| * hscale ^ (r - 1) := by
    intro τ
    exact mul_nonneg (mul_nonneg hC (abs_nonneg _)) (pow_nonneg hspos.le _)
  obtain ⟨E, A, hE, hWA, hρA, hA⟩ :=
    statopia_math_node_3173013762_bd8dc6eb (d := d) (D := D0) (W := 10 * (d + u) * 2 ^ d)
      ((vertIdx K d).attach) Nf (fun τ => Cstar * |a τ| * hscale ^ (r - 1))
      (fun τ => hw τ) hrho hGam
  let initW : Matrix (Fin (d + 1)) (Fin d) ℝ :=
    Matrix.of fun k c => if (c : ℕ) + 1 = (k : ℕ) then (1 : ℝ) else 0
  let initB : Fin (d + 1) → ℝ := fun k => if (k : ℕ) = 0 then (1 : ℝ) else 0
  refine ⟨E + 1, Net.step (d + 1) initW initB A, ?_, ?_, ?_, ?_⟩
  · have h1 : E ≤ (K + 1) ^ d * (D0 + 1) := by
      rw [← hattach_card]
      exact hE
    have h2 : (K + 1) ^ d * (D0 + 1) + 1 ≤ (K + 1) ^ d * (D0 + 2) := by
      have hpos : 0 < (K + 1) ^ d := pow_pos (by omega : 0 < K + 1) d
      calc (K + 1) ^ d * (D0 + 1) + 1 ≤ (K + 1) ^ d * (D0 + 1) + (K + 1) ^ d := by omega
        _ = (K + 1) ^ d * (D0 + 2) := by ring
    have h3 : (K + 1) ^ d * (D0 + 2) = (K + 1) ^ d * (m * (M + b) + 4) := by
      rw [show D0 = m * (M + b) + 2 from rfl]
    calc E + 1 ≤ (K + 1) ^ d * (D0 + 1) + 1 := Nat.add_le_add_right h1 1
      _ ≤ (K + 1) ^ d * (D0 + 2) := h2
      _ = (K + 1) ^ d * (m * (M + b) + 4) := h3
  · intro x hx
    have hxn : ∀ j : Fin d, 0 ≤ x j := fun j => hx.1 j
    have hWk : ∀ (k : Fin (d + 1)) (c : Fin d),
        initW k c = (if ((c : ℕ) + 1 = (k : ℕ)) then (1 : ℝ) else 0) := fun k c => rfl
    have hrow : ∀ k : Fin (d + 1),
        max ((∑ c : Fin d, initW k c * x c) + initB k) 0
          = (if (k : ℕ) = 0 then (1 : ℝ) else x ⟨(k : ℕ) - 1, by omega⟩) := by
      intro k
      by_cases hk : (k : ℕ) = 0
      · have hz : (∑ c : Fin d, initW k c * x c) = 0 := by
          refine Finset.sum_eq_zero (fun c _ => ?_)
          rw [hWk k c]
          have hne : ¬ ((c : ℕ) + 1 = (k : ℕ)) := by omega
          rw [if_neg hne, zero_mul]
        have hb : initB k = 1 := by
          show (if (k : ℕ) = 0 then (1 : ℝ) else 0) = 1
          rw [if_pos hk]
        rw [hz, hb, if_pos hk]
        norm_num
      · have hsum : (∑ c : Fin d, initW k c * x c) = x ⟨(k : ℕ) - 1, by omega⟩ := by
          refine Eq.trans (Finset.sum_eq_single (⟨(k : ℕ) - 1, by omega⟩ : Fin d) ?_ ?_) ?_
          · intro c _ hc
            rw [hWk k c]
            have hne : ¬ ((c : ℕ) + 1 = (k : ℕ)) := by
              intro h
              exact hc (Fin.ext (by show (c : ℕ) = (k : ℕ) - 1; omega))
            rw [if_neg hne, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
          · rw [hWk k]
            have hv : (((⟨(k : ℕ) - 1, by omega⟩ : Fin d) : ℕ) + 1 = (k : ℕ)) := by
              show (k : ℕ) - 1 + 1 = (k : ℕ)
              omega
            rw [if_pos hv, one_mul]
        have hb : initB k = 0 := by
          show (if (k : ℕ) = 0 then (1 : ℝ) else 0) = 0
          rw [if_neg hk]
        rw [hsum, hb, if_neg hk, add_zero]
        exact max_eq_left (hxn _)
    have heval : (Net.step (d + 1) initW initB A).eval x
        = A.eval (fun k : Fin (d + 1) =>
            if (k : ℕ) = 0 then (1 : ℝ) else x ⟨(k : ℕ) - 1, by omega⟩) := by
      show A.eval (fun k : Fin (d + 1) => max ((∑ c : Fin d, initW k c * x c) + initB k) 0)
        = A.eval (fun k : Fin (d + 1) =>
            if (k : ℕ) = 0 then (1 : ℝ) else x ⟨(k : ℕ) - 1, by omega⟩)
      congr 1
      exact funext hrow
    have hmargin : ∀ R : Finset {v : Fin d → ℕ // v ∈ vertIdx K d},
        R ⊆ (vertIdx K d).attach → 0 ≤ 1 + ∑ τ ∈ R, (Nf τ).eval x := by
      intro R _
      have h := hmarg x hx R
      have hlow := (abs_le.mp h).1
      linarith
    have hAy := hA x 1 (fun k : Fin (d + 1) =>
        if (k : ℕ) = 0 then (1 : ℝ) else x ⟨(k : ℕ) - 1, by omega⟩)
      (by
        show (if ((0 : Fin (d + 1)) : ℕ) = 0 then (1 : ℝ)
          else x ⟨((0 : Fin (d + 1)) : ℕ) - 1, by omega⟩) = 1
        rw [if_pos (show ((0 : Fin (d + 1)) : ℕ) = 0 from rfl)])
      (by
        intro j
        have hne : ¬ (((⟨(j : ℕ) + 1, by omega⟩ : Fin (d + 1)) : ℕ) = 0) := by
          show ¬ ((j : ℕ) + 1 = 0)
          omega
        simp only [if_neg hne]
        refine congrArg x (Fin.ext ?_)
        show (j : ℕ) + 1 - 1 = (j : ℕ)
        omega)
      hxn hmargin
    rw [heval, hAy]
    ring
  · show max d (Net.width A) ≤ 10 * (d + u) * 2 ^ d + d + 1
    have hswap : (d + 1) + 10 * (d + u) * 2 ^ d = 10 * (d + u) * 2 ^ d + d + 1 := by ring
    refine max_le ?_ ?_
    · have h1 : d ≤ d + 1 := by omega
      have h2 : d + 1 ≤ 10 * (d + u) * 2 ^ d + (d + 1) :=
        le_add_of_nonneg_left (Nat.zero_le _)
      exact le_trans h1 h2
    · exact le_trans hWA (le_of_eq hswap)
  · have ssnp_nonneg : ∀ (nr nc : ℕ) (W : Matrix (Fin nr) (Fin nc) ℝ)
        (I : Finset (Finset (Fin nr))) (J : Finset (Finset (Fin nc))),
        0 ≤ ssnpNorm I J W := by
      intro nr nc W I J
      unfold ssnpNorm
      refine Real.sSup_nonneg (fun c hc => ?_)
      simp only [Set.mem_setOf_eq] at hc
      obtain ⟨I', -, J', -, rfl⟩ := hc
      unfold opNormSpectral
      refine Real.sSup_nonneg (fun v hv => ?_)
      simp only [Set.mem_setOf_eq] at hv
      obtain ⟨x, -, rfl⟩ := hv
      exact Real.sqrt_nonneg _
    have rhoAux_nonneg : ∀ (dd DD : ℕ) (M : Net dd DD) (I0 : Finset (Finset (Fin dd))),
        0 ≤ M.rhoAux I0 := by
      intro dd DD M
      induction M with
      | base d0 W b =>
          intro I0
          exact ssnp_nonneg 1 d0 W _ I0
      | step m W b rest ih =>
          intro I0
          exact mul_nonneg (ssnp_nonneg m _ W (admissibleIdx W b) I0)
            (ih (admissibleIdx W b))
    have hrowW : ∀ (k : Fin (d + 1)) (z : Fin d → ℝ),
        (∑ c : Fin d, initW k c * z c)
          = (if (k : ℕ) = 0 then (0 : ℝ) else z ⟨(k : ℕ) - 1, by omega⟩) := by
      intro k z
      by_cases hk : (k : ℕ) = 0
      · rw [if_pos hk]
        refine Finset.sum_eq_zero (fun c _ => ?_)
        show (if ((c : ℕ) + 1 = (k : ℕ)) then (1 : ℝ) else 0) * z c = 0
        have hne : ¬ ((c : ℕ) + 1 = (k : ℕ)) := by omega
        rw [if_neg hne, zero_mul]
      · rw [if_neg hk]
        refine Eq.trans (Finset.sum_eq_single (⟨(k : ℕ) - 1, by omega⟩ : Fin d) ?_ ?_) ?_
        · intro c _ hc
          show (if ((c : ℕ) + 1 = (k : ℕ)) then (1 : ℝ) else 0) * z c = 0
          have hne : ¬ ((c : ℕ) + 1 = (k : ℕ)) := by
            intro h
            exact hc (Fin.ext (by show (c : ℕ) = (k : ℕ) - 1; omega))
          rw [if_neg hne, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
        · show (if (((⟨(k : ℕ) - 1, by omega⟩ : Fin d) : ℕ) + 1 = (k : ℕ)) then (1 : ℝ) else 0)
              * z ⟨(k : ℕ) - 1, by omega⟩ = z ⟨(k : ℕ) - 1, by omega⟩
          have hv : (((⟨(k : ℕ) - 1, by omega⟩ : Fin d) : ℕ) + 1 = (k : ℕ)) := by
            show (k : ℕ) - 1 + 1 = (k : ℕ)
            omega
          rw [if_pos hv, one_mul]
    have hstep : ∀ (I : Finset (Fin (d + 1))) (xv : Fin d → ℝ),
        (∑ c : Fin d, xv c ^ 2) = 1 →
        ∑ i ∈ I, (∑ c : Fin d, initW i c * xv c) ^ 2 ≤ 1 := by
      intro I xv hxv
      let f : Fin (d + 1) → ℝ := fun k =>
        if (k : ℕ) = 0 then (0 : ℝ) else xv ⟨(k : ℕ) - 1, by omega⟩
      have h0 : f 0 = 0 := by
        simp only [f]
        rw [if_pos (show ((0 : Fin (d + 1)) : ℕ) = 0 from rfl)]
      have hsucc : ∀ i : Fin d, f i.succ = xv i := by
        intro i
        simp only [f]
        have hne : ¬ (((i.succ : Fin (d + 1)) : ℕ) = 0) := by
          show ¬ ((i : ℕ) + 1 = 0)
          omega
        rw [if_neg hne]
        exact congrArg xv (Fin.ext (by show (i : ℕ) + 1 - 1 = (i : ℕ); omega))
      have htot : (∑ i : Fin (d + 1), (f i) ^ 2) = ∑ c : Fin d, xv c ^ 2 := by
        rw [Fin.sum_univ_succ]
        rw [h0, Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
          by rw [hsucc i])]
        simp
      have hpt : ∀ i ∈ I, (∑ c : Fin d, initW i c * xv c) ^ 2 = (f i) ^ 2 := by
        intro i _
        rw [hrowW i xv]
      have hmono : (∑ i ∈ I, (f i) ^ 2)
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin (d + 1))), (f i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _)
      calc ∑ i ∈ I, (∑ c : Fin d, initW i c * xv c) ^ 2
          = ∑ i ∈ I, (f i) ^ 2 := Finset.sum_congr rfl hpt
        _ ≤ ∑ i : Fin (d + 1), (f i) ^ 2 := hmono
        _ = ∑ c : Fin d, xv c ^ 2 := htot
        _ = 1 := hxv
    have hss : ssnpNorm (admissibleIdx initW initB) {(Finset.univ : Finset (Fin d))} initW
        ≤ 1 := by
      have htrans : ∀ (f : Fin d → ℝ),
          (∑ j : ↥(Finset.univ : Finset (Fin d)), f (j : Fin d)) = ∑ c : Fin d, f c := by
        intro f
        rw [Finset.univ_eq_attach (s := (Finset.univ : Finset (Fin d)))]
        exact Finset.sum_attach _ f
      have hcol : ∀ (i : Fin (d + 1)) (z : ↥(Finset.univ : Finset (Fin d)) → ℝ),
          (∑ j : ↥(Finset.univ : Finset (Fin d)), initW i (j : Fin d) * z j)
            = ∑ c : Fin d, initW i c * z ⟨c, Finset.mem_univ c⟩ := by
        intro i z
        rw [← htrans (fun c => initW i c * z ⟨c, Finset.mem_univ c⟩)]
      unfold ssnpNorm
      refine Real.sSup_le (fun c hc => ?_) zero_le_one
      simp only [Set.mem_setOf_eq] at hc
      obtain ⟨I, -, J, hJ, rfl⟩ := hc
      have hJu : J = Finset.univ := by simpa using hJ
      subst hJu
      unfold opNormSpectral
      refine Real.sSup_le (fun v hv => ?_) zero_le_one
      simp only [Set.mem_setOf_eq] at hv
      obtain ⟨x, hxv, rfl⟩ := hv
      have hx' : (∑ c : Fin d, (x ⟨c, Finset.mem_univ c⟩) ^ 2) = 1 := by
        rw [← htrans (fun c => (x ⟨c, Finset.mem_univ c⟩) ^ 2)]
        exact hxv
      have hT : (∑ i : ↥I, (∑ j : ↥(Finset.univ : Finset (Fin d)),
            (initW.submatrix (fun i : ↥I => (i : Fin (d + 1)))
              (fun j : ↥(Finset.univ : Finset (Fin d)) => (j : Fin d))) i j * x j) ^ 2)
          ≤ 1 := by
        have hrew : (∑ i : ↥I, (∑ j : ↥(Finset.univ : Finset (Fin d)),
              (initW.submatrix (fun i : ↥I => (i : Fin (d + 1)))
                (fun j : ↥(Finset.univ : Finset (Fin d)) => (j : Fin d))) i j * x j) ^ 2)
            = ∑ i ∈ I, (∑ c : Fin d, initW i c * x ⟨c, Finset.mem_univ c⟩) ^ 2 := by
          rw [← Finset.sum_attach I (fun i : Fin (d + 1) =>
            (∑ c : Fin d, initW i c * x ⟨c, Finset.mem_univ c⟩) ^ 2)]
          rw [Finset.univ_eq_attach (s := I)]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          show (∑ j : ↥(Finset.univ : Finset (Fin d)),
              initW (i : Fin (d + 1)) (j : Fin d) * x j) ^ 2
            = (∑ c : Fin d, initW (i : Fin (d + 1)) c * x ⟨c, Finset.mem_univ c⟩) ^ 2
          rw [hcol (i : Fin (d + 1)) x]
        rw [hrew]
        exact hstep I (fun c => x ⟨c, Finset.mem_univ c⟩) hx'
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hT
    have hexp_prod : ∀ (t : Finset {v : Fin d → ℕ // v ∈ vertIdx K d}),
        (∏ τ ∈ t, Real.exp (Cstar * |a τ| * hscale ^ (r - 1)))
          = Real.exp (∑ τ ∈ t, Cstar * |a τ| * hscale ^ (r - 1)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert τ t hnot ih =>
          rw [Finset.prod_insert hnot, Finset.sum_insert hnot, ih, Real.exp_add]
    have hprod : (∏ τ ∈ (vertIdx K d).attach, (1 + Cstar * |a τ| * hscale ^ (r - 1)))
        ≤ Real.exp (Cstar * (3 / 2 : ℝ) ^ d) := by
      have h1 : (∏ τ ∈ (vertIdx K d).attach, (1 + Cstar * |a τ| * hscale ^ (r - 1)))
          ≤ ∏ τ ∈ (vertIdx K d).attach,
              Real.exp (Cstar * |a τ| * hscale ^ (r - 1)) := by
        refine Finset.prod_le_prod (fun τ _ => ?_) (fun τ _ => ?_)
        · linarith [hGam τ]
        · linarith [Real.add_one_le_exp (Cstar * |a τ| * hscale ^ (r - 1))]
      calc (∏ τ ∈ (vertIdx K d).attach, (1 + Cstar * |a τ| * hscale ^ (r - 1)))
          ≤ ∏ τ ∈ (vertIdx K d).attach,
              Real.exp (Cstar * |a τ| * hscale ^ (r - 1)) := h1
        _ = Real.exp (∑ τ ∈ (vertIdx K d).attach,
              Cstar * |a τ| * hscale ^ (r - 1)) := hexp_prod _
        _ ≤ Real.exp (Cstar * (3 / 2 : ℝ) ^ d) := Real.exp_le_exp.mpr hsum_le
    show ssnpNorm (admissibleIdx initW initB) {(Finset.univ : Finset (Fin d))} initW
        * A.rhoAux (admissibleIdx initW initB) ≤ Real.exp (Cstar * (3 / 2 : ℝ) ^ d)
    have hmul : ssnpNorm (admissibleIdx initW initB) {(Finset.univ : Finset (Fin d))} initW
        * A.rhoAux (admissibleIdx initW initB)
        ≤ 1 * (∏ τ ∈ (vertIdx K d).attach, (1 + Cstar * |a τ| * hscale ^ (r - 1))) :=
      mul_le_mul hss (hρA (admissibleIdx initW initB))
        (rhoAux_nonneg (d + 1) E A (admissibleIdx initW initB)) zero_le_one
    calc ssnpNorm (admissibleIdx initW initB) {(Finset.univ : Finset (Fin d))} initW
          * A.rhoAux (admissibleIdx initW initB)
        ≤ 1 * (∏ τ ∈ (vertIdx K d).attach, (1 + Cstar * |a τ| * hscale ^ (r - 1))) := hmul
      _ = (∏ τ ∈ (vertIdx K d).attach, (1 + Cstar * |a τ| * hscale ^ (r - 1))) := one_mul _
      _ ≤ Real.exp (Cstar * (3 / 2 : ℝ) ^ d) := hprod
  /- @proof-region region.target-node.session.8ef4451e34bafae1 end -/

end Statlib.Imported

