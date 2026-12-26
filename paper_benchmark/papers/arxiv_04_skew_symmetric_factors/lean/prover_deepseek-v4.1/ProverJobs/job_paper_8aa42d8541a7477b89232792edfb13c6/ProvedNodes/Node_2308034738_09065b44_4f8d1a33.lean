import Lean
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.Vocabulary
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.Base

namespace PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false in
theorem dense_pointwise_to_uniform_upgrade_09065b44 : ∀ (K : Set ℂ) (hK_compact : IsCompact K) (hK_nonempty : K.Nonempty)
    (D : Set ℂ) (hD_sub : D ⊆ K) (hD_dense : K ⊆ closure D)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N0 : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (F : K → E) (Fn : ℕ → K → E)
    (hF_lip : ∀ a b : K, ‖F a - F b‖ ≤ L * ‖(a : ℂ) - (b : ℂ)‖)
    (hFn_lip : ∀ n : ℕ, N0 ≤ n →
      ∀ a b : K, ‖Fn n a - Fn n b‖ ≤ L * ‖(a : ℂ) - (b : ℂ)‖)
    (h_point : ∀ z : D,
      Tendsto (fun n : ℕ => Fn n ⟨(z : ℂ), hD_sub z.2⟩) atTop
        (𝓝 (F ⟨(z : ℂ), hD_sub z.2⟩))),
    Tendsto (fun n : ℕ => ⨆ a : K, ‖Fn n a - F a‖) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.dae9236ec911afba begin -/
  intro K hK_compact hK_nonempty D hD_sub hD_dense E _ _ N0 L hL F Fn hF_lip hFn_lip h_point
  haveI : Nonempty K :=
    ⟨⟨hK_nonempty.choose, hK_nonempty.choose_spec⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 4
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := δ / (L + 1)
  have hL1pos : 0 < L + 1 := by linarith
  have hηpos : 0 < η := div_pos hδpos hL1pos
  have hLη : L * η ≤ δ := by
    dsimp [η]
    have hle : L * δ ≤ δ * (L + 1) := by nlinarith
    have h : (L * δ) / (L + 1) ≤ δ := (div_le_iff₀ hL1pos).2 hle
    simpa [mul_div_assoc] using h
  have hnet : ∃ t : Finset D, ∀ a : K, ∃ z ∈ t, dist (a : ℂ) (z : ℂ) ≤ η := by
    let U : D → Set ℂ := fun z => Metric.ball (z : ℂ) η
    have hUopen : ∀ z : D, IsOpen (U z) := fun z => by
      simpa [U] using Metric.isOpen_ball
    have hcover : (K : Set ℂ) ⊆ ⋃ z : D, U z := by
      intro x hx
      have hxcl : x ∈ closure (D : Set ℂ) := hD_dense hx
      rw [Metric.mem_closure_iff] at hxcl
      obtain ⟨y, hyD, hxy⟩ := hxcl η hηpos
      refine Set.mem_iUnion.2 ⟨⟨y, hyD⟩, ?_⟩
      simpa [U, Metric.mem_ball, dist_comm] using hxy
    obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover U hUopen hcover
    refine ⟨t, ?_⟩
    intro a
    have ha : (a : ℂ) ∈ ⋃ z ∈ t, U z := ht a.2
    simp only [Set.mem_iUnion] at ha
    obtain ⟨z, hzt, haz⟩ := ha
    exact ⟨z, hzt, le_of_lt (by simpa [U, Metric.mem_ball] using haz)⟩
  obtain ⟨t, htnet⟩ := hnet
  let Nz : D → ℕ := fun z =>
    Classical.choose ((Metric.tendsto_atTop.mp (h_point z)) δ hδpos)
  have hNz : ∀ z : D, ∀ n : ℕ, Nz z ≤ n →
      dist (Fn n ⟨(z : ℂ), hD_sub z.2⟩) (F ⟨(z : ℂ), hD_sub z.2⟩) < δ := by
    intro z
    exact Classical.choose_spec ((Metric.tendsto_atTop.mp (h_point z)) δ hδpos)
  let N : ℕ := max N0 (t.sup Nz)
  refine ⟨N, ?_⟩
  intro n hn
  have hn0 : N0 ≤ n := le_trans (le_max_left N0 (t.sup Nz)) hn
  have hbound : ∀ a : K, ‖Fn n a - F a‖ ≤ 3 * δ := by
    intro a
    obtain ⟨z, hzt, haz⟩ := htnet a
    let zK : K := ⟨(z : ℂ), hD_sub z.2⟩
    have hnz : Nz z ≤ n :=
      le_trans (le_trans (Finset.le_sup hzt) (le_max_right N0 (t.sup Nz))) hn
    have hdist_le : ‖(a : ℂ) - (zK : ℂ)‖ ≤ η := by
      simpa [zK, dist_eq_norm] using haz
    have hdist_le' : ‖(zK : ℂ) - (a : ℂ)‖ ≤ η := by
      simpa only [norm_sub_rev] using hdist_le
    have hFn_close : ‖Fn n a - Fn n zK‖ ≤ δ := by
      have h := hFn_lip n hn0 a zK
      exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hdist_le hL) hLη)
    have hpoint_close : ‖Fn n zK - F zK‖ < δ := by
      have h := hNz z n hnz
      simpa [zK, dist_eq_norm] using h
    have hF_close : ‖F zK - F a‖ ≤ δ := by
      have h := hF_lip zK a
      exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hdist_le' hL) hLη)
    have htri :
        ‖Fn n a - F a‖ ≤
          ‖Fn n a - Fn n zK‖ + ‖Fn n zK - F zK‖ + ‖F zK - F a‖ := by
      calc
        ‖Fn n a - F a‖
            = ‖(Fn n a - Fn n zK) + (Fn n zK - F zK) + (F zK - F a)‖ := by
                congr 1
                abel
        _ ≤ ‖(Fn n a - Fn n zK) + (Fn n zK - F zK)‖ + ‖F zK - F a‖ :=
              norm_add_le _ _
        _ ≤ (‖Fn n a - Fn n zK‖ + ‖Fn n zK - F zK‖) + ‖F zK - F a‖ := by
              linarith [norm_add_le (Fn n a - Fn n zK) (Fn n zK - F zK)]
    have hlt : ‖Fn n a - F a‖ < 3 * δ := by
      nlinarith [htri, hFn_close, hpoint_close, hF_close]
    exact le_of_lt hlt
  have hbdd : BddAbove (Set.range (fun a : K => ‖Fn n a - F a‖)) := by
    refine ⟨3 * δ, ?_⟩
    rintro y ⟨a, rfl⟩
    exact hbound a
  have hnonneg : 0 ≤ ⨆ a : K, ‖Fn n a - F a‖ := by
    let a0 : K := ⟨hK_nonempty.choose, hK_nonempty.choose_spec⟩
    exact le_trans (norm_nonneg (Fn n a0 - F a0)) (le_ciSup hbdd a0)
  have hsup_le : (⨆ a : K, ‖Fn n a - F a‖) ≤ 3 * δ := ciSup_le hbound
  have h3lt : 3 * δ < ε := by dsimp [δ]; linarith
  have hfinal : (⨆ a : K, ‖Fn n a - F a‖) < ε := lt_of_le_of_lt hsup_le h3lt
  simpa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hfinal
  /- @proof-region region.target-node.session.dae9236ec911afba end -/

end Statlib.Imported

