import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2028282963_bc56ef4f_a637cd67
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3842022307_5fa7d58f_8c32635c

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem smooth_compact_support_c1_tensor_approximation_ecf37c88 : ∀ (d n : ℕ) (hn : 0 < n)
    (F : (Fin n → DataSpace d) → ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F),
    ∃ (G : ℕ → (Fin n → DataSpace d) → ℝ) (ε : ℕ → ℝ),
      (∀ k : ℕ, 0 < ε k) ∧
      Tendsto ε atTop (𝓝 (0 : ℝ)) ∧
      ∀ k : ℕ,
        (∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Fin n → DataSpace d → ℝ),
          (∀ j : Fin m, ∀ i : Fin n, SmoothCompactSupport (f j i)) ∧
          ∀ z : Fin n → DataSpace d,
            G k z = ∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i)) ∧
        (∀ z : Fin n → DataSpace d, |G k z - F z| ≤ ε k) ∧
        (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
          |pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a -
           pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤ ε k) := by
  /- @proof-region region.target-node.session.d344b9ce4262f4c9 begin -/
  intro d n hn F hF
  classical
  by_cases hd : d = 0
  · subst d
    let z0 : Fin n → DataSpace 0 := fun _ _ => 0
    let b0 : ContDiffBump (0 : DataSpace 0) :=
      { rIn := 1
        rOut := 2
        rIn_pos := by norm_num
        rIn_lt_rOut := by norm_num }
    let f0 : DataSpace 0 → ℝ := b0
    have hf0_smooth : SmoothCompactSupport f0 := by
      refine ⟨?_, ?_⟩
      · simpa [f0] using b0.contDiff (n := ⊤)
      · simpa [f0] using b0.hasCompactSupport
    have hf0_one : ∀ y : DataSpace 0, f0 y = 1 := by
      intro y
      apply b0.one_of_mem_closedBall
      have hy : y = 0 := by
        funext a
        exact Fin.elim0 a
      have hmem : y ∈ Metric.closedBall (0 : DataSpace 0) b0.rIn := by
        rw [hy]
        simpa using b0.rIn_pos.le
      exact hmem
    let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hε_pos : ∀ k : ℕ, 0 < ε k := by
      intro k
      dsimp [ε]
      positivity
    have hε_tend : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
      simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let G : ℕ → (Fin n → DataSpace 0) → ℝ := fun _ z => F z
    refine ⟨G, ε, hε_pos, hε_tend, ?_⟩
    intro k
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨1, fun _ => F z0, fun _ _ => f0, ?_, ?_⟩
      · intro j i
        exact hf0_smooth
      · intro z
        have hz : z = z0 := Subsingleton.elim z z0
        simp [G, hz, hf0_one]
    · intro z
      dsimp [G]
      simpa using (hε_pos k).le
    · intro z i a
      exact Fin.elim0 a
  · have hR_exists :
        ∃ R : ℝ, 0 < R ∧
          ∀ z : Fin n → DataSpace d, (∃ (i : Fin n) (a : Fin d), R ≤ |z i a|) → F z = 0 := by
      obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → DataSpace d)).mp hF.2.isBounded
      refine ⟨max r 0 + 1, by positivity, ?_⟩
      intro z hz
      by_contra hne
      have hz_supp : z ∈ Function.support F := hne
      have hz_closure : z ∈ closure (Function.support F) := subset_closure hz_supp
      have hnorm_le_r : ‖z‖ ≤ r := by
        simpa [Metric.mem_closedBall] using hr hz_closure
      obtain ⟨i, a, ha⟩ := hz
      have hcoord1 : |z i a| ≤ ‖z i‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (z i) a
      have hcoord2 : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
      have hR_le : max r 0 + 1 ≤ ‖z‖ := le_trans ha (le_trans hcoord1 hcoord2)
      have hr_lt : r < max r 0 + 1 := lt_of_le_of_lt (le_max_left r 0) (lt_add_one _)
      linarith
    obtain ⟨R, hRpos, hFsupp⟩ := hR_exists
    let b : ContDiffBump (0 : ℝ) :=
      { rIn := R
        rOut := R + 1
        rIn_pos := hRpos
        rIn_lt_rOut := by linarith }
    let ρ : ℝ → ℝ := b
    have hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := by
      simpa [ρ] using b.contDiff (n := ⊤)
    have hρ_one : ∀ t : ℝ, |t| ≤ R → ρ t = 1 := by
      intro t ht
      apply b.one_of_mem_closedBall
      simpa [Metric.mem_closedBall, Real.dist_eq, b] using ht
    have hρ_zero : ∀ t : ℝ, R + 1 ≤ |t| → ρ t = 0 := by
      intro t ht
      have hnotmem : t ∉ Metric.ball (0 : ℝ) b.rOut := by
        simp [Metric.mem_ball, Real.dist_eq, b]
        linarith
      have hnotsupp : t ∉ Function.support (b : ℝ → ℝ) := by
        simpa [b.support_eq] using hnotmem
      by_contra hne
      exact hnotsupp (by simpa [Function.mem_support, ρ] using hne)
    let uncoord : (Fin n × Fin d → ℝ) → (Fin n → DataSpace d) :=
      fun x i a => x (i, a)
    let coord : (Fin n → DataSpace d) → (Fin n × Fin d → ℝ) :=
      fun z q => z q.1 q.2
    let fcoord : (Fin n × Fin d → ℝ) → ℝ := fun x => F (uncoord x)
    have huncoord_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) uncoord := by
      rw [contDiff_pi]
      intro i
      rw [contDiff_pi]
      intro a
      exact contDiff_apply ℝ ℝ (i, a)
    have hfcoord_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fcoord := by
      simpa [fcoord] using hF.1.comp huncoord_smooth
    have hfcoord_supp : ∀ x : Fin n × Fin d → ℝ,
        (∃ q : Fin n × Fin d, R ≤ |x q|) → fcoord x = 0 := by
      intro x hx
      obtain ⟨⟨i, a⟩, hq⟩ := hx
      simpa [fcoord, uncoord] using hFsupp (uncoord x) ⟨i, a, hq⟩
    haveI : Nonempty (Fin n × Fin d) :=
      ⟨(⟨0, hn⟩, ⟨0, Nat.pos_of_ne_zero hd⟩)⟩
    have hApprox : ∀ η : ℝ, 0 < η → ∃ P : MvPolynomial (Fin n × Fin d) ℝ,
        ∀ (x : Fin n × Fin d → ℝ) (q : Fin n × Fin d),
          |MvPolynomial.eval x P * (∏ i : Fin n × Fin d, ρ (x i)) - fcoord x| ≤ η ∧
          |deriv (fun t : ℝ =>
                MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : Fin n × Fin d → ℝ)) P *
                  (∏ i : Fin n × Fin d,
                    ρ ((x + t • (Pi.single q (1 : ℝ) : Fin n × Fin d → ℝ)) i))) 0 -
            deriv (fun t : ℝ =>
                fcoord (x + t • (Pi.single q (1 : ℝ) : Fin n × Fin d → ℝ))) 0| ≤ η := by
      intro η hη
      exact smooth_cutoff_c1_approximation_on_coordinates_bc56ef4f
        (I := Fin n × Fin d) R hRpos ρ hρ_smooth hρ_one hρ_zero
        fcoord hfcoord_smooth hfcoord_supp η hη
    let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hε_pos : ∀ k : ℕ, 0 < ε k := by
      intro k
      dsimp [ε]
      positivity
    have hε_tend : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
      simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let Pseq : ℕ → MvPolynomial (Fin n × Fin d) ℝ :=
      fun k => Classical.choose (hApprox (ε k) (hε_pos k))
    have hPseq : ∀ (k : ℕ) (x : Fin n × Fin d → ℝ) (q : Fin n × Fin d),
        |MvPolynomial.eval x (Pseq k) * (∏ i : Fin n × Fin d, ρ (x i)) - fcoord x| ≤ ε k ∧
        |deriv (fun t : ℝ =>
              MvPolynomial.eval (x + t • (Pi.single q (1 : ℝ) : Fin n × Fin d → ℝ)) (Pseq k) *
                (∏ i : Fin n × Fin d,
                  ρ ((x + t • (Pi.single q (1 : ℝ) : Fin n × Fin d → ℝ)) i))) 0 -
          deriv (fun t : ℝ =>
              fcoord (x + t • (Pi.single q (1 : ℝ) : Fin n × Fin d → ℝ))) 0| ≤ ε k := by
      intro k
      exact Classical.choose_spec (hApprox (ε k) (hε_pos k))
    let G : ℕ → (Fin n → DataSpace d) → ℝ := fun k z =>
      MvPolynomial.eval (coord z) (Pseq k) * (∏ q : Fin n × Fin d, ρ (coord z q))
    have hmv_eval_diff : ∀ (p : MvPolynomial (Fin n × Fin d) ℝ)
        (x : Fin n × Fin d → ℝ),
        DifferentiableAt ℝ (fun y => MvPolynomial.eval y p) x := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
          intro x
          simpa using (differentiableAt_const (𝕜 := ℝ) (x := x) (c := a))
      | add p q hp hq =>
          intro x
          have hfun : (fun y => MvPolynomial.eval y (p + q)) =
              fun y => MvPolynomial.eval y p + MvPolynomial.eval y q := by
            funext y
            rw [MvPolynomial.eval_add]
          rw [hfun]
          exact (hp x).add (hq x)
      | mul_X p s hp =>
          intro x
          have hfun : (fun y => MvPolynomial.eval y (p * MvPolynomial.X s)) =
              fun y => MvPolynomial.eval y p * y s := by
            funext y
            rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
          rw [hfun]
          exact (hp x).mul (by fun_prop)
    refine ⟨G, ε, hε_pos, hε_tend, ?_⟩
    intro k
    refine ⟨?_, ?_, ?_⟩
    · let s := (Pseq k).support
      let m := s.card
      let e : ↥s ≃ Fin m := s.equivFin
      let vexp : Fin m → (Fin n × Fin d →₀ ℕ) := fun j => (e.symm j).val
      let c : Fin m → ℝ := fun j => MvPolynomial.coeff (vexp j) (Pseq k)
      let f : Fin m → Fin n → DataSpace d → ℝ := fun j i y =>
        (∏ a : Fin d, (y a) ^ (vexp j (i, a))) * (∏ a : Fin d, ρ (y a))
      have hblock : ∀ w : Fin d → ℕ,
          SmoothCompactSupport (fun y : DataSpace d =>
            (∏ a : Fin d, (y a) ^ (w a)) * (∏ a : Fin d, ρ (y a))) := by
        intro w
        constructor
        · have hpoly : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun y : DataSpace d => ∏ a : Fin d, (y a) ^ (w a)) := by
            have h := contDiff_prod (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
              (t := Finset.univ)
              (f := fun (a : Fin d) (y : DataSpace d) => (y a) ^ (w a))
              (by
                intro a ha
                exact (contDiff_apply ℝ ℝ a).pow (w a))
            simpa using h
          have hcut : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
              (fun y : DataSpace d => ∏ a : Fin d, ρ (y a)) := by
            have h := contDiff_prod (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
              (t := Finset.univ)
              (f := fun (a : Fin d) (y : DataSpace d) => ρ (y a))
              (by
                intro a ha
                exact hρ_smooth.comp (contDiff_apply ℝ ℝ a))
            simpa using h
          exact hpoly.mul hcut
        · have hbox : IsCompact
              (Set.univ.pi (fun _ : Fin d => Set.Icc (-(R + 1)) (R + 1))) :=
            isCompact_univ_pi (fun _ : Fin d => isCompact_Icc)
          have hsupp : Function.support (fun y : DataSpace d =>
                (∏ a : Fin d, (y a) ^ (w a)) * (∏ a : Fin d, ρ (y a))) ⊆
              Set.univ.pi (fun _ : Fin d => Set.Icc (-(R + 1)) (R + 1)) := by
            intro y hy
            simp only [Set.mem_univ_pi, Set.mem_Icc]
            intro a
            have hprod_ne : (∏ b : Fin d, ρ (y b)) ≠ 0 := by
              intro hzero
              exact hy (by simp [hzero])
            have hne_a : ρ (y a) ≠ 0 :=
              (Finset.prod_ne_zero_iff.mp hprod_ne) a (Finset.mem_univ a)
            have hlt : |y a| < R + 1 := by
              by_contra hnot
              exact hne_a (hρ_zero (y a) (le_of_not_gt hnot))
            exact abs_le.mp (le_of_lt hlt)
          have hclose : closure (Function.support (fun y : DataSpace d =>
                (∏ a : Fin d, (y a) ^ (w a)) * (∏ a : Fin d, ρ (y a)))) ⊆
              Set.univ.pi (fun _ : Fin d => Set.Icc (-(R + 1)) (R + 1)) :=
            closure_minimal hsupp hbox.isClosed
          change IsCompact (closure (Function.support (fun y : DataSpace d =>
            (∏ a : Fin d, (y a) ^ (w a)) * (∏ a : Fin d, ρ (y a)))))
          exact IsCompact.of_isClosed_subset hbox isClosed_closure hclose
      refine ⟨m, c, f, ?_, ?_⟩
      · intro j i
        simpa [f] using hblock (fun a => vexp j (i, a))
      · intro z
        let χz : ℝ := ∏ q : Fin n × Fin d, ρ (z q.1 q.2)
        let mon : (Fin n × Fin d →₀ ℕ) → ℝ := fun w =>
          ∏ q : Fin n × Fin d, (z q.1 q.2) ^ (w q)
        have hprod_eq : ∀ w : Fin n × Fin d →₀ ℕ,
            (∏ i : Fin n, (fun y : DataSpace d =>
              (∏ a : Fin d, (y a) ^ (w (i, a))) * (∏ a : Fin d, ρ (y a))) (z i)) =
            mon w * χz := by
          intro w
          have hdist : (∏ i : Fin n,
                ((∏ a : Fin d, (z i a) ^ (w (i, a))) * (∏ a : Fin d, ρ (z i a)))) =
              (∏ i : Fin n, ∏ a : Fin d, (z i a) ^ (w (i, a))) *
                (∏ i : Fin n, ∏ a : Fin d, ρ (z i a)) := by
            simpa using (Finset.prod_mul_distrib (s := Finset.univ)
              (f := fun i : Fin n => ∏ a : Fin d, (z i a) ^ (w (i, a)))
              (g := fun i : Fin n => ∏ a : Fin d, ρ (z i a)))
          have hpow : (∏ i : Fin n, ∏ a : Fin d, (z i a) ^ (w (i, a))) =
              ∏ q : Fin n × Fin d, (z q.1 q.2) ^ (w q) := by
            rw [← Fintype.prod_prod_type
              (f := fun q : Fin n × Fin d => (z q.1 q.2) ^ (w q))]
          have hcut : (∏ i : Fin n, ∏ a : Fin d, ρ (z i a)) =
              ∏ q : Fin n × Fin d, ρ (z q.1 q.2) := by
            rw [← Fintype.prod_prod_type
              (f := fun q : Fin n × Fin d => ρ (z q.1 q.2))]
          simpa [χz, mon, hpow, hcut] using hdist
        have heval_all : MvPolynomial.eval (coord z) (Pseq k) =
            ∑ w ∈ s, MvPolynomial.coeff w (Pseq k) * mon w := by
          rw [MvPolynomial.eval_eq]
          refine Finset.sum_congr rfl ?_
          intro w hw
          congr 1
          have hprod_all : (∏ q ∈ w.support, (coord z q) ^ (w q)) =
              ∏ q : Fin n × Fin d, (z q.1 q.2) ^ (w q) := by
            have h := Finsupp.prod_of_support_subset w (Finset.subset_univ _)
              (fun q e => (coord z q) ^ e) (by intro q hq; simp)
            simpa [Finsupp.prod, coord] using h
          simpa [mon] using hprod_all
        have hsum_equiv : (∑ j : Fin m, c j * mon (vexp j)) =
            ∑ w ∈ s, MvPolynomial.coeff w (Pseq k) * mon w := by
          let g : ↥s → ℝ := fun u => MvPolynomial.coeff u.val (Pseq k) * mon u.val
          calc
            (∑ j : Fin m, c j * mon (vexp j))
                = ∑ j : Fin m, g (e.symm j) := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  simp [g, c, vexp]
            _ = ∑ u : ↥s, g u := Equiv.sum_comp e.symm g
            _ = ∑ w ∈ s, MvPolynomial.coeff w (Pseq k) * mon w := by
                  simpa [g, Finset.univ_eq_attach] using Finset.sum_attach s
                    (fun w => MvPolynomial.coeff w (Pseq k) * mon w)
        have hsum_fin : (∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i)) =
            G k z := by
          calc
            (∑ j : Fin m, c j * ∏ i : Fin n, f j i (z i))
                = ∑ j : Fin m, c j * (mon (vexp j) * χz) := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  have h := hprod_eq (vexp j)
                  simpa [f, h]
            _ = (∑ j : Fin m, c j * mon (vexp j)) * χz := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  ring
            _ = (∑ w ∈ s, MvPolynomial.coeff w (Pseq k) * mon w) * χz := by
                  rw [hsum_equiv]
            _ = MvPolynomial.eval (coord z) (Pseq k) * χz := by
                  rw [heval_all]
            _ = G k z := by
                  simp [G, χz, coord]
        exact hsum_fin.symm
    · intro z
      let q0 : Fin n × Fin d := Classical.arbitrary _
      have hval := (hPseq k (coord z) q0).1
      simpa [G, fcoord, uncoord, coord] using hval
    · intro z i a
      let q : Fin n × Fin d := (i, a)
      let v : Fin n × Fin d → ℝ := Pi.single q (1 : ℝ)
      let vd : DataSpace d := Pi.single a (1 : ℝ)
      let Hc : (Fin n × Fin d → ℝ) → ℝ := fun x =>
        MvPolynomial.eval x (Pseq k) * (∏ r : Fin n × Fin d, ρ (x r))
      let T : DataSpace d →L[ℝ] (Fin n → DataSpace d) :=
        ContinuousLinearMap.pi (fun j : Fin n =>
          if j = i then ContinuousLinearMap.id ℝ (DataSpace d) else 0)
      let zExcept : Fin n → DataSpace d := Function.update z i 0
      have hupdate_eq : (fun y : DataSpace d => Function.update z i y) =
          fun y => zExcept + T y := by
        funext y
        ext j
        by_cases hj : j = i
        · subst hj
          simp [zExcept, T, Function.update]
        · simp [zExcept, T, Function.update, hj]
      have hupdate_diff : DifferentiableAt ℝ
          (fun y : DataSpace d => Function.update z i y) (z i) := by
        rw [hupdate_eq]
        exact (differentiableAt_const zExcept).add T.differentiableAt
      have hcoord_diff_at : DifferentiableAt ℝ coord (Function.update z i (z i)) := by
        fun_prop
      have hcoord_update_diff : DifferentiableAt ℝ
          (fun y : DataSpace d => coord (Function.update z i y)) (z i) :=
        DifferentiableAt.comp (x := z i) hcoord_diff_at hupdate_diff
      have hpoly_diff : DifferentiableAt ℝ
          (fun x => MvPolynomial.eval x (Pseq k)) (coord z) :=
        hmv_eval_diff (Pseq k) (coord z)
      have hprod_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x : Fin n × Fin d → ℝ => ∏ r : Fin n × Fin d, ρ (x r)) := by
        have h := contDiff_prod (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
          (t := Finset.univ)
          (f := fun (r : Fin n × Fin d) (x : Fin n × Fin d → ℝ) => ρ (x r))
          (by
            intro r hr
            exact hρ_smooth.comp (contDiff_apply ℝ ℝ r))
        simpa using h
      have hprod_diff : DifferentiableAt ℝ
          (fun x : Fin n × Fin d → ℝ => ∏ r : Fin n × Fin d, ρ (x r)) (coord z) :=
        (hprod_smooth.differentiable (by simp)).differentiableAt
      have hHc_diff : DifferentiableAt ℝ Hc (coord z) := by
        dsimp [Hc]
        exact hpoly_diff.mul hprod_diff
      have hG_diff : DifferentiableAt ℝ
          (fun y : DataSpace d => G k (Function.update z i y)) (z i) := by
        have heq : (fun y : DataSpace d => G k (Function.update z i y)) =
            fun y => Hc (coord (Function.update z i y)) := by
          funext y
          rfl
        rw [heq]
        have hHc_diff' : DifferentiableAt ℝ Hc (coord (Function.update z i (z i))) := by
          simpa using hHc_diff
        exact DifferentiableAt.comp (x := z i) hHc_diff' hcoord_update_diff
      have hF_glob_diff : Differentiable ℝ F := by
        exact hF.1.differentiable (by simp)
      have hF_diff : DifferentiableAt ℝ
          (fun y : DataSpace d => F (Function.update z i y)) (z i) :=
        DifferentiableAt.comp (x := z i) hF_glob_diff.differentiableAt hupdate_diff
      have hcoord_path : ∀ t : ℝ,
          uncoord (coord z + t • v) = Function.update z i (z i + t • vd) := by
        intro t
        funext j b
        by_cases hj : j = i
        · subst hj
          simp [uncoord, coord, v, vd, q, Pi.single_apply, Function.update]
        · simp [uncoord, coord, v, vd, q, Pi.single_apply, Function.update, hj]
      have hpde_G : pderiv (fun y : DataSpace d => G k (Function.update z i y)) (z i) a
          = deriv (fun t : ℝ => Hc (coord z + t • v)) 0 := by
        unfold pderiv
        rw [← DifferentiableAt.lineDeriv_eq_fderiv hG_diff]
        simp only [lineDeriv]
        have hfun : (fun t : ℝ => G k (Function.update z i (z i + t • vd))) =
            fun t : ℝ => Hc (coord z + t • v) := by
          funext t
          have hcp : coord (Function.update z i (z i + t • vd)) = coord z + t • v := by
            have hc := congrArg coord (hcoord_path t).symm
            simpa [coord, uncoord] using hc
          simp [Hc, G, hcp]
        rw [hfun]
      have hpde_F : pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a
          = deriv (fun t : ℝ => fcoord (coord z + t • v)) 0 := by
        unfold pderiv
        rw [← DifferentiableAt.lineDeriv_eq_fderiv hF_diff]
        simp only [lineDeriv]
        have hfun : (fun t : ℝ => F (Function.update z i (z i + t • vd))) =
            fun t : ℝ => fcoord (coord z + t • v) := by
          funext t
          simp [fcoord, hcoord_path t]
        rw [hfun]
      have hbound := (hPseq k (coord z) q).2
      rw [hpde_G, hpde_F]
      simpa [Hc, v, q] using hbound
  /- @proof-region region.target-node.session.d344b9ce4262f4c9 end -/

end Statlib.Imported

