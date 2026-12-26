import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_1644621378_b0bb4615_1deaf80d
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_1865486078_337e386b_25d53243
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_2721079162_0df0f7a9_7e88e5d7
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_4239918983_e91f8559_4b8dcbf9

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem complex_differentiable_real_restriction_contdiff_3acc4630 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (G : (Fin d → ℂ) → ℂ)
    (hG : Differentiable ℂ G),
    ContDiff ℝ ⊤ (fun y : Fin d → ℝ => G (fun j : Fin d => (y j : ℂ))) := by
  /- @proof-region region.target-node.session.d6a6c6a5ea7feee0 begin -/
  intro d hd G hG
  have hdpos : 1 ≤ d := hd
  have hdpos' : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hdpos'' : 0 < d := hdpos'
  have hpart : ∀ j : Fin d,
      Differentiable ℂ (fun z : Fin d → ℂ => fderiv ℂ G z (Pi.single j (1 : ℂ))) :=
    fun j => complex_partial_derivative_differentiable_b0bb4615 d j G hG
  let f : (Fin d → ℝ) → ℂ := fun y => G (fun j : Fin d => (y j : ℂ))
  change ContDiff ℝ ⊤ f
  have hanalytic : ∀ x : Fin d → ℝ, AnalyticAt ℝ f x := by
    intro x
    let a : Fin d → ℂ := fun j => (x j : ℂ)
    let ρ : Fin d → ℝ := fun _ => (1 / 2 : ℝ)
    let R : Fin d → ℝ := fun _ => (1 : ℝ)
    have hρ : ∀ j : Fin d, 0 ≤ ρ j := by intro j; norm_num [ρ]
    have hρR : ∀ j : Fin d, ρ j < R j := by intro j; norm_num [ρ, R]
    let c : (Fin d → ℕ) → ℂ := fun α =>
      (((2 * (Real.pi : ℂ)) * Complex.I) ^ d)⁻¹ *
        (((List.finRange d).foldl
          (fun (F : (Fin d → ℂ) → ℂ) (j : Fin d) =>
            fun (w : Fin d → ℂ) =>
              ∫ t in (0 : ℝ)..(2 * Real.pi),
                F (Function.update w j
                      (a j + (R j : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) *
                  (Complex.I * (R j : ℂ) *
                    Complex.exp (Complex.I * (t : ℂ))))
          (fun (ζ : Fin d → ℂ) =>
            G ζ / ∏ j : Fin d, (ζ j - a j) ^ (α j + 1))) a)
    have hgeo := polydisc_geometric_power_series_expansion_0df0f7a9
      d hd G hG a ρ R hρ hρR
    dsimp only at hgeo
    have hlen_multiWord : ∀ α : Fin d → ℕ, (multiWord α).length = ∑ j : Fin d, α j := by
      intro α
      simp [multiWord, List.length_flatMap, Fin.sum_univ_def]
    let hom : ∀ (n : ℕ) (α : Fin d → ℕ),
        ContinuousMultilinearMap ℝ (fun _ : Fin n => (Fin d → ℝ)) ℂ :=
      fun n α =>
        if hα : (∑ j : Fin d, α j) = n then
          (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c α)).compContinuousLinearMap
            (fun r : Fin n =>
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
                ((multiWord α).get ⟨r.1, by rw [hlen_multiWord α, hα]; exact r.2⟩))
        else 0
    let p : FormalMultilinearSeries ℝ (Fin d → ℝ) ℂ := fun n =>
      ∑ α ∈ Finset.Nat.antidiagonalTuple d n, hom n α
    have hprod_diag : ∀ (n : ℕ) (α : Fin d → ℕ) (hα : (∑ j : Fin d, α j) = n)
        (g : Fin d → ℂ),
        (∏ r : Fin n, g ((multiWord α).get
          ⟨r.1, by rw [hlen_multiWord α, hα]; exact r.2⟩))
          = ∏ j : Fin d, g j ^ α j := by
      intro n α hα g
      let e : Fin n ≃ Fin (multiWord α).length :=
        finCongr (by rw [hlen_multiWord α, hα])
      have h1 : (∏ r : Fin n, g ((multiWord α).get
            ⟨r.1, by rw [hlen_multiWord α, hα]; exact r.2⟩))
          = ∏ s : Fin (multiWord α).length, g ((multiWord α).get s) := by
        refine Fintype.prod_equiv e
          (fun r : Fin n => g ((multiWord α).get
            ⟨r.1, by rw [hlen_multiWord α, hα]; exact r.2⟩))
          (fun s : Fin (multiWord α).length => g ((multiWord α).get s)) ?_
        intro r
        simp [e, finCongr_apply]
      rw [h1]
      rw [← List.prod_ofFn]
      have hlist : List.ofFn (fun s : Fin (multiWord α).length =>
            g ((multiWord α).get s)) = List.map g (multiWord α) := by
        simpa using List.ofFn_getElem_eq_map (multiWord α) g
      rw [hlist]
      have hflat : ∀ (l : List (Fin d)),
          (l.flatMap (fun j => List.replicate (α j) (g j))).prod =
            (l.map (fun j => g j ^ α j)).prod := by
        intro l
        induction l with
        | nil => simp
        | cons j l ih =>
            simp [List.flatMap_cons, List.prod_append, List.prod_replicate, ih, pow_succ]
      have hmap : List.map g (multiWord α) =
          (List.finRange d).flatMap (fun j => List.replicate (α j) (g j)) := by
        simp [multiWord, List.map_flatMap, List.map_replicate]
      rw [hmap, hflat]
      simpa [Fin.prod_univ_def] using
        (show ((List.finRange d).map (fun j : Fin d => g j ^ α j)).prod =
            ∏ j : Fin d, g j ^ α j by simp [Fin.prod_univ_def])
    have hhom_diag : ∀ (n : ℕ) (α : Fin d → ℕ)
        (hmem : α ∈ Finset.Nat.antidiagonalTuple d n) (y : Fin d → ℝ),
        (hom n α) (fun _ : Fin n => y - x) =
          c α * ∏ j : Fin d, (((y j - x j : ℝ) : ℂ) ^ α j) := by
      intro n α hmem y
      have hα : (∑ j : Fin d, α j) = n :=
        (Finset.Nat.mem_antidiagonalTuple).mp hmem
      simp only [hom, dif_pos hα, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiRing_apply]
      rw [Complex.real_smul]
      simp only [ContinuousLinearMap.proj_apply, Pi.sub_apply]
      push_cast
      rw [hprod_diag n α hα (fun j : Fin d => ((y j : ℂ) - (x j : ℂ)))]
      ring
    have hp_eval : ∀ (n : ℕ) (y : Fin d → ℝ),
        (p n) (fun _ : Fin n => y - x) =
          ∑ α ∈ Finset.Nat.antidiagonalTuple d n,
            c α * ∏ j : Fin d, (((y j - x j : ℝ) : ℂ) ^ α j) := by
      intro n y
      simp only [p, ContinuousMultilinearMap.sum_apply]
      refine Finset.sum_congr rfl ?_
      intro α hmem
      exact hhom_diag n α hmem y
    have hgroup : ∀ (z : Fin d → ℂ), (∀ j : Fin d, ‖z j - a j‖ ≤ ρ j) →
        HasSum (fun n : ℕ => ∑ α ∈ Finset.Nat.antidiagonalTuple d n,
          c α * ∏ j : Fin d, (z j - a j) ^ α j) (G z) := by
      intro z hz
      let term : (Fin d → ℕ) → ℂ :=
        fun α => c α * ∏ j : Fin d, (z j - a j) ^ α j
      have hsum : HasSum term (G z) := (hgeo.1 z hz).2
      let S : ℕ → Finset (Fin d → ℕ) := fun n => Finset.Nat.antidiagonalTuple d n
      let eprod : (Σ n : ℕ, ↥(S n)) ≃ ((n : ℕ) × ↥(S n)) :=
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          left_inv := fun x => by cases x; rfl
          right_inv := fun x => rfl }
      let e : (Σ n : ℕ, ↥(S n)) ≃ (Fin d → ℕ) :=
        eprod.trans (Finset.Nat.sigmaAntidiagonalTupleEquivTuple d)
      have hF : HasSum (fun x : Σ n : ℕ, ↥(S n) => term (e x)) (G z) :=
        (Equiv.hasSum_iff e).mpr hsum
      refine HasSum.sigma hF ?_
      intro n
      have hfs : (∑ x ∈ (S n).attach, term (e ⟨n, x⟩)) =
          ∑ α ∈ S n, term α := by
        have heval : ∀ x : ↥(S n), e ⟨n, x⟩ = x.1 := by
          intro x
          funext j
          dsimp [e, eprod]
          exact Finset.Nat.sigmaAntidiagonalTupleEquivTuple_apply d ⟨n, x⟩ j
        simp only [heval]
        rw [Finset.sum_attach]
      simpa [hfs] using (hasSum_fintype (fun x : ↥(S n) => term (e ⟨n, x⟩)))
    have hproj_norm : ∀ j : Fin d,
        ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j‖ ≤ 1 := by
      intro j
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
      intro v
      simpa using norm_le_pi_norm v j
    have hnorm_hom : ∀ (n : ℕ) (α : Fin d → ℕ), (∑ j : Fin d, α j) = n →
        ‖hom n α‖ ≤ ‖c α‖ := by
      intro n α hα
      simp only [hom, dif_pos hα]
      have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c α))
        (fun r : Fin n =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
            ((multiWord α).get ⟨r.1, by rw [hlen_multiWord α, hα]; exact r.2⟩))
      calc
        ‖(ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c α)).compContinuousLinearMap
            (fun r : Fin n =>
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
                ((multiWord α).get ⟨r.1, by rw [hlen_multiWord α, hα]; exact r.2⟩))‖
            ≤ ‖ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c α)‖ *
                ∏ r : Fin n, ‖ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : Fin d => ℝ)
                  ((multiWord α).get ⟨r.1, by rw [hlen_multiWord α, hα]; exact r.2⟩)‖ := hcomp
        _ ≤ ‖ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c α)‖ := by
              have hprod : (∏ r : Fin n, ‖ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : Fin d => ℝ)
                  ((multiWord α).get ⟨r.1, by rw [hlen_multiWord α, hα]; exact r.2⟩)‖) ≤ 1 := by
                apply Finset.prod_le_one
                · intro r _
                  exact norm_nonneg _
                · intro r _
                  exact hproj_norm _
              nlinarith [norm_nonneg (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c α))]
        _ = ‖c α‖ := by rw [ContinuousMultilinearMap.norm_mkPiRing]
    have hp_norm_le : ∀ n : ℕ,
        ‖p n‖ ≤ ∑ α ∈ Finset.Nat.antidiagonalTuple d n, ‖c α‖ := by
      intro n
      simp only [p]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro α hα
      exact hnorm_hom n α ((Finset.Nat.mem_antidiagonalTuple).mp hα)
    have hcoeff_sum : Summable (fun α : Fin d → ℕ =>
        ‖c α‖ * (1 / 2 : ℝ) ^ (∑ j : Fin d, α j)) := by
      let z0 : Fin d → ℂ := fun j => a j + ((1 / 2 : ℝ) : ℂ)
      have hz0 : ∀ j : Fin d, ‖z0 j - a j‖ ≤ ρ j := by
        intro j
        simp [z0, ρ]
      have hs := (hgeo.1 z0 hz0).1
      simpa [z0, c, norm_mul, norm_pow, Finset.prod_pow_eq_pow_sum] using hs
    have hcoeff_grouped : HasSum (fun n : ℕ =>
        ∑ α ∈ Finset.Nat.antidiagonalTuple d n,
          ‖c α‖ * (1 / 2 : ℝ) ^ (∑ j : Fin d, α j))
        (∑' α : Fin d → ℕ, ‖c α‖ * (1 / 2 : ℝ) ^ (∑ j : Fin d, α j)) := by
      let f : (Fin d → ℕ) → ℝ := fun α => ‖c α‖ * (1 / 2 : ℝ) ^ (∑ j : Fin d, α j)
      have hsum : HasSum f (∑' α : Fin d → ℕ, f α) := hcoeff_sum.hasSum
      let S : ℕ → Finset (Fin d → ℕ) := fun n => Finset.Nat.antidiagonalTuple d n
      let eprod : (Σ n : ℕ, ↥(S n)) ≃ ((n : ℕ) × ↥(S n)) :=
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          left_inv := fun x => by cases x; rfl
          right_inv := fun x => rfl }
      let e : (Σ n : ℕ, ↥(S n)) ≃ (Fin d → ℕ) :=
        eprod.trans (Finset.Nat.sigmaAntidiagonalTupleEquivTuple d)
      have hF : HasSum (fun x : Σ n : ℕ, ↥(S n) => f (e x))
          (∑' α : Fin d → ℕ, f α) :=
        (Equiv.hasSum_iff e).mpr hsum
      refine HasSum.sigma hF ?_
      intro n
      have heval : ∀ x : ↥(S n), e ⟨n, x⟩ = x.1 := by
        intro x
        funext j
        dsimp [e, eprod]
        exact Finset.Nat.sigmaAntidiagonalTupleEquivTuple_apply d ⟨n, x⟩ j
      have hfin := hasSum_fintype (fun x : ↥(S n) => f (e ⟨n, x⟩))
      simp only [heval] at hfin
      rw [Finset.sum_coe_sort] at hfin
      simpa [f] using hfin
    have hcoeff_grouped_summable : Summable (fun n : ℕ =>
        ∑ α ∈ Finset.Nat.antidiagonalTuple d n,
          ‖c α‖ * (1 / 2 : ℝ) ^ (∑ j : Fin d, α j)) :=
      hcoeff_grouped.summable
    have hcoeff_n_summable : Summable (fun n : ℕ =>
        ∑ α ∈ Finset.Nat.antidiagonalTuple d n, ‖c α‖ * (1 / 2 : ℝ) ^ n) := by
      refine hcoeff_grouped_summable.congr ?_
      intro n
      apply Finset.sum_congr rfl
      intro α hα
      rw [(Finset.Nat.mem_antidiagonalTuple).mp hα]
    have hp_half_summable : Summable (fun n : ℕ => ‖p n‖ * (1 / 2 : ℝ) ^ n) := by
      refine Summable.of_nonneg_of_le ?_ ?_ hcoeff_n_summable
      · intro n
        exact mul_nonneg (norm_nonneg _) (pow_nonneg (by norm_num) _)
      · intro n
        calc
          ‖p n‖ * (1 / 2 : ℝ) ^ n
              ≤ (∑ α ∈ Finset.Nat.antidiagonalTuple d n, ‖c α‖) *
                  (1 / 2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_right (hp_norm_le n) (pow_nonneg (by norm_num) _)
          _ = ∑ α ∈ Finset.Nat.antidiagonalTuple d n,
                ‖c α‖ * (1 / 2 : ℝ) ^ n := by
                rw [Finset.sum_mul]
    let rr : NNReal := ⟨(1 / 2 : ℝ), by norm_num⟩
    have hradius : (rr : ENNReal) ≤ p.radius := by
      refine FormalMultilinearSeries.le_radius_of_summable p ?_
      simpa [rr] using hp_half_summable
    have htest : HasFPowerSeriesOnBall f p x (rr : ENNReal) := by
      constructor
      · exact hradius
      · exact ENNReal.coe_pos.mpr (by
          rw [← NNReal.coe_lt_coe]
          simp [rr])
      · intro y hy
        have hy_metric : y ∈ Metric.ball (0 : Fin d → ℝ) (1 / 2 : ℝ) := by
          simpa [rr, Metric.mem_ball, EMetric.mem_ball, edist_dist] using hy
        have hy_norm : ‖y‖ < (1 / 2 : ℝ) := by
          simpa [dist_eq_norm] using (Metric.mem_ball.mp hy_metric)
        have hz_y : ∀ j : Fin d,
            ‖(fun j : Fin d => (((x + y) j : ℝ) : ℂ)) j - a j‖ ≤ ρ j := by
          intro j
          have hcoord : |y j| ≤ ‖y‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm y j
          have hnorm : ‖(((x + y) j : ℝ) : ℂ) - (x j : ℂ)‖ = |y j| := by
            have hxy : ((x + y) j : ℝ) - x j = y j := by simp
            rw [← Complex.ofReal_sub, hxy, Complex.norm_real, Real.norm_eq_abs]
          simp only [a, ρ]
          rw [hnorm]
          exact le_trans hcoord (le_of_lt hy_norm)
        have hsum_y := hgroup (fun j : Fin d => (((x + y) j : ℝ) : ℂ)) hz_y
        have hp_y : ∀ n : ℕ, (p n) (fun _ : Fin n => y) =
            ∑ α ∈ Finset.Nat.antidiagonalTuple d n,
              c α * ∏ j : Fin d, ((y j : ℂ) ^ α j) := by
          intro n
          have h := hp_eval n (x + y)
          simpa [Pi.add_apply, Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_sub] using h
        simpa [hp_y, f, a] using hsum_y
    exact htest.analyticAt
  exact contDiff_iff_contDiffAt.mpr fun x => (hanalytic x).contDiffAt
  /- @proof-region region.target-node.session.d6a6c6a5ea7feee0 end -/

end Statlib.Imported

