import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1280689835_7a2fb7d9_d3664a70
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1325763312_e46c0c32_70c8b716
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_433497337_f92833a2_c0dd0631

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530


set_option maxHeartbeats 1000000
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem entropy_displacement_6c158dbb : ∀ (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ell : ℝ) (hell : 0 < ell)
    (R : Matrix (Fin m) (Fin r) ℝ)
    (hR : ∀ j : Fin m, (∑ k : Fin r, R j k ^ (2 : ℕ)) = 1)
    (b c : ℝ) (hb : 0 ≤ b) (hbc : b < c) (hc : c ≤ (1 : ℝ) / 2)
    (tau beta lam : ℝ) (htau : 0 < tau) (hbeta : 0 < beta) (hlam : |lam| ≤ ell / 1024),
    let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
      Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
        (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
    let Omega : Matrix (Fin m) (Fin m) ℝ := R * R.transpose
    let T (t : ℝ) : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ) :=
      LinearMap.toContinuousLinearMap
        ((Matrix.mulVecLin (Real.sqrt (max t 0) • R)).comp
          (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap)
    let F (x : Fin m → ℝ) : ℝ := (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
    let U (t : ℝ) (x : Fin m → ℝ) : ℝ := -(∫ g, F (x + T t g) ∂gamma)
    let e (j : Fin m) : Fin m → ℝ := Pi.single j (1 : ℝ)
    let p (t : ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ (U t) x (e j)
    let H (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
      fun j k => iteratedFDeriv ℝ 2 (U t) x ![e j, e k]
    let B (t : ℝ) : ℝ :=
      if 0 < t then min ell⁻¹ (Real.sqrt (2 * Real.pi * t))⁻¹ else ell⁻¹
    let P (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (p t x)
    let q (t : ℝ) (x : Fin m → ℝ) : ℝ := ∑ j : Fin m, p t x j
    let D2q (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
      fun j k => iteratedFDeriv ℝ 2 (q t) x ![e j, e k]
    let Ip (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := H t x * (P t x)⁻¹ * H t x
    let K (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := (2 : ℝ) • Ip t x - D2q t x
    let Idm : Matrix (Fin m) (Fin m) ℝ := 1
    let Ptau (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := P t x + tau • Idm
    let Itau (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
      H t x * (Ptau t x)⁻¹ * H t x
    let Phi (v : Fin m → ℝ) : ℝ :=
      ∑ j : Fin m, (∫ s in (0 : ℝ)..v j, Real.log (beta * (s + tau)))
    let correction (t : ℝ) (y : Fin m → ℝ) : Fin m → ℝ :=
      fun j => lam * Real.log (beta * (p t y j + tau))
    let quad (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ :=
      ∑ j : Fin m, v j * M.mulVec v j
    let traceTerm (t : ℝ) (y : Fin m → ℝ) : ℝ :=
      Matrix.trace (Omega * H t y * (Ptau t y - lam • H t y)⁻¹ * H t y)
    ∃ Y : ℝ → (Fin m → ℝ) → (Fin m → ℝ),
      let u (t : ℝ) (x : Fin m → ℝ) : ℝ :=
        let y := Y t x
        U t y + (∑ j : Fin m, p t y j * (x j - y j)) + lam * Phi (p t y)
      let J (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
        let y := Y t x
        (Idm - lam • ((Ptau t y)⁻¹ * H t y))⁻¹
      let D2u (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
        fun j k => iteratedFDeriv ℝ 2 (u t) x ![e j, e k]
      ContinuousOn (fun z : ℝ × (Fin m → ℝ) => Y z.1 z.2)
        (Set.Icc b c ×ˢ (Set.univ : Set (Fin m → ℝ))) ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) (fun z : ℝ × (Fin m → ℝ) => Y z.1 z.2)
        (Set.Ioo b c ×ˢ (Set.univ : Set (Fin m → ℝ))) ∧
      (∀ t : ℝ, t ∈ Set.Icc b c →
        LipschitzWith (1 / 3 : NNReal) (correction t) ∧
        ∀ x : Fin m → ℝ,
          let y := Y t x
          y = x + correction t y ∧
          (∀ z : Fin m → ℝ, z = x + correction t z → z = y) ∧
          ‖y - x‖ ≤ |lam| * sSup ((fun v : ℝ => |Real.log (beta * (v + tau))|) '' Set.Icc 0 (B t)) ∧
          HasFDerivAt (Y t) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (J t x))) x ∧
          D2u t x = H t y * J t x ∧
          ((1 / 2 : ℝ) * Matrix.trace (Omega * Itau t y) ≤ traceTerm t y ∧
            traceTerm t y ≤ 2 * Matrix.trace (Omega * Itau t y)) ∧
          (∀ j : Fin m, (∑ k : Fin m, |(J t x - Idm) j k|) ≤ (1 : ℝ) / 2) ∧
          (∀ v : Fin m → ℝ, quad (K t y) ((J t x - Idm).mulVec v) ≤ quad (K t y) v / 16384) ∧
          (∀ delta : ℝ, 0 ≤ delta → 6 * delta ≤ ell / 10000 →
            ∀ x' v : Fin m → ℝ, ‖x' - x‖ ≤ 4 * delta →
              |quad (D2u t x' - D2u t x) v| ≤ 144 * delta * quad (K t y) v)) ∧
      (∀ t : ℝ, t ∈ Set.Ioo b c → ∀ x : Fin m → ℝ,
        HasDerivAt (fun s : ℝ => u s x)
          ((1 / 2 : ℝ) * Matrix.trace (Omega * D2u t x) - (lam / 2) * traceTerm t (Y t x)) t) := by
  /- @proof-region region.target-node.session.6f3134dd5926a2b9 begin -/
  classical
  intro m r hm' hr' ell hell R hrows b c hb hbc hc tau beta lam htau hbeta hlam gamma Omega T F U e p H B P q Dq2 Ip K I Ptau Itau Phi correction quad traceTerm
  · have hface (t : ℝ) := weighted_face_curvature_e46c0c32 m r hm' hr' ell hell (T t)
    have hp (t : ℝ) (x : Fin m → ℝ) (j : Fin m) : 0 < p t x j :=
      ((hface t x).1 j).2
    have hrow (t : ℝ) (x : Fin m → ℝ) (j : Fin m) :
        (∑ k : Fin m, |((P t x)⁻¹ * H t x) j k|) ≤ 3 / ell :=
      (hface t x).2.1 j
    have henergy (t : ℝ) (x v : Fin m → ℝ) :
        0 ≤ quad (Ip t x) v ∧ quad (Ip t x) v ≤ quad (K t x) v ∧
          quad (K t x) v ≤ (12 / ell ^ (2 : ℕ)) * quad (P t x) v :=
      (hface t x).2.2.1 v
    obtain ⟨hUs, hpcont, hUjoint, hpupper, hheat⟩ :=
      logistic_gaussian_heat_regular_7a2fb7d9 m r hm' hr' ell hell R hrows
    have hUs' (t : ℝ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (U t) := hUs t
    have hpcont' : Continuous (fun z : ℝ × (Fin m → ℝ) => p z.1 z.2) := hpcont
    have hUjoint' : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
        (fun z : ℝ × (Fin m → ℝ) => U z.1 z.2)
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ))) := hUjoint
    have hpupper' (t : ℝ) (ht : 0 ≤ t) (x : Fin m → ℝ) (j : Fin m) :
        p t x j ≤ B t := hpupper t ht x j
    have hheat' (t : ℝ) (ht : 0 < t) (x : Fin m → ℝ) :
        HasDerivAt (fun s : ℝ => U s x) (Matrix.trace (Omega * H t x) / 2) t := by
      convert hheat t ht x using 1 <;> first | rfl | ring
    have hcorrLip (t : ℝ) (y z : Fin m → ℝ) :
        ‖correction t y - correction t z‖ ≤ (1 / 3 : ℝ) * ‖y - z‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      let d : ℝ := 3 * ‖y - z‖ / ell
      have hd : 0 ≤ d := by dsimp [d]; positivity
      have hyz : z + (y - z) = y := by abel
      have hrat : Real.exp (-d) ≤ p t y j / p t z j ∧ p t y j / p t z j ≤ Real.exp d := by
        have hh := (hface t z).2.2.2.2.2 (y - z) j
        change Real.exp (-d) ≤ p t (z + (y - z)) j / p t z j ∧
          p t (z + (y - z)) j / p t z j ≤ Real.exp d at hh
        rwa [hyz] at hh
      have hlow : Real.exp (-d) ≤ 1 := by
        simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (show -d ≤ 0 by linarith))
      have hhigh : 1 ≤ Real.exp d := by
        simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hd)
      have hzpos := hp t z j
      have hypos := hp t y j
      have hden := add_pos hzpos htau
      have hnum := add_pos hypos htau
      have hlo : Real.exp (-d) ≤ (p t y j + tau) / (p t z j + tau) := by
        apply (le_div_iff₀ hden).mpr
        have h₁ := (le_div_iff₀ hzpos).mp hrat.1
        have h₂ := mul_le_mul_of_nonneg_right hlow htau.le
        rw [mul_add]
        linarith
      have hhi : (p t y j + tau) / (p t z j + tau) ≤ Real.exp d := by
        apply (div_le_iff₀ hden).mpr
        have h₁ := (div_le_iff₀ hzpos).mp hrat.2
        have h₂ := mul_le_mul_of_nonneg_right hhigh htau.le
        rw [mul_add]
        linarith
      have hloglo := Real.log_le_log (Real.exp_pos _) hlo
      have hloghi := Real.log_le_log (div_pos hnum hden) hhi
      rw [Real.log_exp, Real.log_div hnum.ne' hden.ne'] at hloglo
      rw [Real.log_exp, Real.log_div hnum.ne' hden.ne'] at hloghi
      change ‖lam * Real.log (beta * (p t y j + tau)) -
        lam * Real.log (beta * (p t z j + tau))‖ ≤ _
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, Real.log_mul hbeta.ne' hnum.ne',
        Real.log_mul hbeta.ne' hden.ne', add_sub_add_left_eq_sub]
      calc
        _ ≤ |lam| * d := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hloglo, hloghi⟩) (abs_nonneg _)
        _ ≤ (ell / 1024) * d := mul_le_mul_of_nonneg_right hlam hd
        _ ≤ (1 / 3 : ℝ) * ‖y - z‖ := by
          have he : (ell / 1024) * d = (3 / 1024 : ℝ) * ‖y - z‖ := by
            dsimp [d]
            field_simp
          rw [he]
          exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
    let k : NNReal := ⟨1 / 3, by positivity⟩
    have hcontract (t : ℝ) (x : Fin m → ℝ) :
        ContractingWith k (fun y => x + correction t y) := by
      refine ⟨by change (1 / 3 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      intro y z
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
      exact hcorrLip t y z
    let Y : ℝ → (Fin m → ℝ) → Fin m → ℝ := fun t x =>
      ContractingWith.fixedPoint (fun y => x + correction t y) (hcontract t x)
    have hYeq (t : ℝ) (x : Fin m → ℝ) : Y t x = x + correction t (Y t x) :=
      (hcontract t x).fixedPoint_isFixedPt.symm
    have hYuniq (t : ℝ) (x z : Fin m → ℝ) (hz : z = x + correction t z) : z = Y t x :=
      (hcontract t x).fixedPoint_unique hz.symm
    have hYcompare (t s : ℝ) (x z : Fin m → ℝ) :
        ‖Y t x - Y s z‖ ≤ (3 / 2 : ℝ) *
          ‖(x + correction t (Y s z)) - (z + correction s (Y s z))‖ := by
      have hh : Y t x - Y s z =
          (correction t (Y t x) - correction t (Y s z)) +
          ((x + correction t (Y s z)) - (z + correction s (Y s z))) := by
        conv_lhs => rw [hYeq t x, hYeq s z]
        abel
      have hn := norm_add_le (correction t (Y t x) - correction t (Y s z))
        ((x + correction t (Y s z)) - (z + correction s (Y s z)))
      rw [← hh] at hn
      have hl := hcorrLip t (Y t x) (Y s z)
      linarith
    have hYlip (t : ℝ) (x z : Fin m → ℝ) :
        ‖Y t x - Y t z‖ ≤ (3 / 2 : ℝ) * ‖x - z‖ := by
      have hh := hYcompare t t x z
      rw [show (x + correction t (Y t z)) - (z + correction t (Y t z)) = x - z by abel] at hh
      exact hh
    have hcorrCont : Continuous (fun z : ℝ × (Fin m → ℝ) => correction z.1 z.2) := by
      apply continuous_pi
      intro j
      have hpc : Continuous (fun z : ℝ × (Fin m → ℝ) => p z.1 z.2 j) :=
        (continuous_apply j).comp hpcont'
      have hh : Continuous (fun z : ℝ × (Fin m → ℝ) => beta * (p z.1 z.2 j + tau)) := by
        fun_prop
      exact continuous_const.mul (hh.log fun z =>
        (mul_pos hbeta (add_pos (hp z.1 z.2 j) htau)).ne')
    have hYcont : Continuous (fun z : ℝ × (Fin m → ℝ) => Y z.1 z.2) := by
      rw [continuous_iff_continuousAt]
      intro w
      let f : ℝ × (Fin m → ℝ) → (Fin m → ℝ) :=
        fun z => z.2 + correction z.1 (Y w.1 w.2)
      have hg : Continuous (fun z : ℝ × (Fin m → ℝ) => (z.1, Y w.1 w.2)) := by fun_prop
      have hcf : Continuous f := continuous_snd.add (hcorrCont.comp hg)
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp (hcf.continuousAt (x := w))
        (ε / 2) (by positivity)
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have h1 := hYcompare z.1 w.1 z.2 w.2
      have h2 := hbound hz
      rw [dist_eq_norm] at h2 ⊢
      change ‖f z - f w‖ < ε / 2 at h2
      change ‖Y z.1 z.2 - Y w.1 w.2‖ ≤ (3 / 2 : ℝ) * ‖f z - f w‖ at h1
      linarith
    have hYbound (t : ℝ) (ht : 0 ≤ t) (x : Fin m → ℝ) :
        ‖Y t x - x‖ ≤ |lam| * sSup ((fun s : ℝ => |Real.log (beta * (s + tau))|) ''
          Set.Icc (0 : ℝ) (B t)) := by
      let image := (fun s : ℝ => |Real.log (beta * (s + tau))|) '' Set.Icc (0 : ℝ) (B t)
      have hcont : ContinuousOn (fun s : ℝ => |Real.log (beta * (s + tau))|)
          (Set.Icc 0 (B t)) := by
        have hlin : Continuous (fun s : ℝ => beta * (s + tau)) := by fun_prop
        apply (hlin.continuousOn.log ?_).abs
        intro s hs
        exact (mul_pos hbeta (add_pos_of_nonneg_of_pos hs.1 htau)).ne'
      have hbounded : BddAbove image := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
      have hs (j : Fin m) : |Real.log (beta * (p t (Y t x) j + tau))| ≤ sSup image :=
        le_csSup hbounded ⟨p t (Y t x) j, ⟨(hp t (Y t x) j).le, hpupper' t ht (Y t x) j⟩, rfl⟩
      have hs0 : 0 ≤ sSup image := (abs_nonneg _).trans (hs ⟨0, by omega⟩)
      rw [show Y t x - x = correction t (Y t x) by
        conv_lhs => rw [hYeq t x]
        abel]
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg lam) hs0)).2
      intro j
      change ‖lam * Real.log (beta * (p t (Y t x) j + tau))‖ ≤ |lam| * sSup image
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg lam)
    let X := Fin m → ℝ
    let n : WithTop ENat := (⊤ : ENat)
    let S : Set (ℝ × X) := Set.Ioi 0 ×ˢ Set.univ
    have hS : IsOpen S := isOpen_Ioi.prod isOpen_univ
    have hps (t : ℝ) : ContDiff ℝ n (p t) := by
      apply contDiff_pi.mpr
      intro j
      have hh : ContDiff ℝ n (fderiv ℝ (U t)) :=
        (hUs' t).fderiv_right (by simp [n])
      exact hh.clm_apply contDiff_const
    have hcorrS (t : ℝ) : ContDiff ℝ n (correction t) := by
      apply contDiff_pi.mpr
      intro j
      have hpj : ContDiff ℝ n (fun x => p t x j) := contDiff_pi.mp (hps t) j
      have hf : ContDiff ℝ n (fun x => beta * (p t x j + tau)) :=
        contDiff_const.mul (hpj.add contDiff_const)
      exact contDiff_const.mul (hf.log fun x =>
        (mul_pos hbeta (add_pos (hp t x j) htau)).ne')
    have hpJ : ContDiffOn ℝ n (fun z : ℝ × X => p z.1 z.2) S := by
      apply contDiffOn_pi.mpr
      intro j
      have hh : ContDiffOn ℝ n (fderiv ℝ (fun z : ℝ × X => U z.1 z.2)) S :=
        hUjoint'.fderiv_of_isOpen hS (by simp [n])
      refine (hh.clm_apply (g := fun _ => (0, e j)) contDiffOn_const).congr ?_
      intro z hz
      let A : X →L[ℝ] ℝ × X := ContinuousLinearMap.inr ℝ ℝ X
      have hA : HasFDerivAt (fun x : X => (z.1, x)) A z.2 := by
        convert (hasFDerivAt_const (c := z.1) z.2).prodMk (hasFDerivAt_id z.2) using 1
      have hF := (hUjoint'.contDiffAt (hS.mem_nhds hz)).differentiableAt
        (by simp) |>.hasFDerivAt
      have hd : fderiv ℝ (U z.1) z.2 =
          (fderiv ℝ (fun w : ℝ × X => U w.1 w.2) z).comp A := by
        have hcomp := (hF.comp z.2 hA).fderiv
        simpa only [Function.comp_def, Prod.eta] using hcomp
      change (fderiv ℝ (U z.1) z.2) (e j) = _
      rw [hd]
      rfl
    have hcorrJ : ContDiffOn ℝ n (fun z : ℝ × X => correction z.1 z.2) S := by
      apply contDiffOn_pi.mpr
      intro j
      have hpj : ContDiffOn ℝ n (fun z : ℝ × X => p z.1 z.2 j) S :=
        contDiffOn_pi.mp hpJ j
      have hf : ContDiffOn ℝ n (fun z : ℝ × X => beta * (p z.1 z.2 j + tau)) S :=
        contDiffOn_const.mul (hpj.add contDiffOn_const)
      exact contDiffOn_const.mul (hf.log fun z _ =>
        (mul_pos hbeta (add_pos (hp z.1 z.2 j) htau)).ne')
    have hLip (t : ℝ) : LipschitzWith (1 / 3 : NNReal) (correction t) := by
      apply LipschitzWith.of_dist_le_mul
      intro y z
      simpa only [dist_eq_norm] using hcorrLip t y z
    have hinj (A : X →L[ℝ] X) (hA : ‖A‖ ≤ (1 / 3 : ℝ)) :
        Function.Injective (ContinuousLinearMap.id ℝ X - A) := by
      intro v w he
      have hzero : (ContinuousLinearMap.id ℝ X - A) (v - w) = 0 := by
        rw [map_sub, he, sub_self]
      have hfix : v - w = A (v - w) := sub_eq_zero.mp hzero
      have hn := (A.le_opNorm (v - w)).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg (v - w)))
      have heq : ‖v - w‖ = ‖A (v - w)‖ := congrArg norm hfix
      have hh : ‖v - w‖ = 0 := by linarith [norm_nonneg (v - w)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hh)
    have hInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [CompleteSpace E] [FiniteDimensional ℝ E] {f g : E → E} {a : E}
        (hfa : ContDiffAt ℝ n f a) (hfi : Function.Injective (fderiv ℝ f a))
        (hfinj : Function.Injective f) (hfg : ∀ z, f (g z) = z) : ContDiffAt ℝ n g (f a) := by
      let L := fderiv ℝ f a
      have hsurj := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hfi
      let L' : E ≃L[ℝ] E := (LinearEquiv.ofBijective L.toLinearMap
        ⟨hfi, hsurj⟩).toContinuousLinearEquiv
      have hn : n ≠ 0 := by simp [n]
      have hs : HasStrictFDerivAt f (L' : E →L[ℝ] E) a := hfa.hasStrictFDerivAt hn
      have hd := hs.hasFDerivAt
      have hh := hfa.to_localInverse hd hn
      apply hh.congr_of_eventuallyEq
      filter_upwards [hs.eventually_right_inverse] with z hz
      exact hfinj ((hfg z).trans hz.symm)
    have hback (t : ℝ) (x : X) : Y t x - correction t (Y t x) = x := by
      exact sub_eq_iff_eq_add.mpr (hYeq t x)
    have hforw (t : ℝ) : Function.Injective (fun y : X => y - correction t y) := by
      intro v w he
      change v - correction t v = w - correction t w at he
      have he' : v - w = correction t v - correction t w := by
        calc
          v - w = (v - correction t v) - (w - correction t w) +
              (correction t v - correction t w) := by abel
          _ = _ := by rw [he, sub_self, zero_add]
      have hn := hcorrLip t v w
      rw [← he'] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (v - w)]))
    have hYs (t : ℝ) : ContDiff ℝ n (Y t) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      let y := Y t x
      let f : X → X := fun v => v - correction t v
      have hfa : ContDiffAt ℝ n f y := (contDiff_id.sub (hcorrS t)).contDiffAt
      let A := fderiv ℝ (correction t) y
      have hd : HasFDerivAt (correction t) A y :=
        ((hcorrS t).differentiable (by simp [n]) y).hasFDerivAt
      have hfd : HasFDerivAt f (ContinuousLinearMap.id ℝ X - A) y :=
        (hasFDerivAt_id y).sub hd
      have hfi : Function.Injective (fderiv ℝ f y) := by
        rw [hfd.fderiv]
        exact hinj A (hd.le_of_lipschitz (hLip t))
      have hh := hInv hfa hfi (hforw t) (hback t)
      have hx : f y = x := hback t x
      rwa [hx] at hh
    have hYj : ContDiffOn ℝ n (fun z : ℝ × X => Y z.1 z.2) S := by
      let f : ℝ × X → ℝ × X := fun z => (z.1, z.2 - correction z.1 z.2)
      let g : ℝ × X → ℝ × X := fun z => (z.1, Y z.1 z.2)
      have hfg (z : ℝ × X) : f (g z) = z := by
        change (z.1, Y z.1 z.2 - correction z.1 (Y z.1 z.2)) = z
        rw [hback]
      have hfinj : Function.Injective f := by
        rintro ⟨t, y⟩ ⟨s, w⟩ he
        have het : t = s := congrArg Prod.fst he
        subst s
        exact congrArg (Prod.mk t) (hforw t (congrArg Prod.snd he))
      have hfc : ContDiffOn ℝ n f S :=
        contDiffOn_fst.prodMk (contDiffOn_snd.sub hcorrJ)
      intro z hz
      let w := g z
      have hw : w ∈ S := ⟨hz.1, Set.mem_univ _⟩
      have hfa := hfc.contDiffAt (hS.mem_nhds hw)
      let C : ℝ × X → X := fun v => correction v.1 v.2
      let A := fderiv ℝ C w
      let D := fderiv ℝ (correction w.1) w.2
      have hAd : HasFDerivAt C A w :=
        ((hcorrJ.contDiffAt (hS.mem_nhds hw)).differentiableAt (by simp [n])).hasFDerivAt
      have hD : A.comp (ContinuousLinearMap.inr ℝ ℝ X) = D := by
        have hi : HasFDerivAt (fun x : X => (w.1, x)) (ContinuousLinearMap.inr ℝ ℝ X) w.2 := by
          convert (hasFDerivAt_const (c := w.1) w.2).prodMk (hasFDerivAt_id w.2) using 1
        have hd := (hAd.comp w.2 hi).fderiv
        simpa only [Function.comp_def, C, D, Prod.eta] using hd.symm
      have hfd : HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ X).prod
          (ContinuousLinearMap.snd ℝ ℝ X - A)) w :=
        (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.prodMk
          ((ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.sub hAd)
      have hfi : Function.Injective (fderiv ℝ f w) := by
        rw [hfd.fderiv]
        rintro ⟨s, v⟩ ⟨s', v'⟩ he
        have hs : s = s' := congrArg Prod.fst he
        subst s'
        have hz' : ((ContinuousLinearMap.fst ℝ ℝ X).prod
            (ContinuousLinearMap.snd ℝ ℝ X - A)) (0, v - v') = 0 := by
          have he' := congrArg Prod.snd he
          have hh : ((s, v) : ℝ × X) - (s, v') = (0, v - v') := by simp
          rw [← hh, map_sub, he, sub_self]
        have hd' : ‖D‖ ≤ (1 / 3 : ℝ) :=
          ((hcorrS w.1).differentiable (by simp [n]) w.2).hasFDerivAt.le_of_lipschitz (hLip w.1)
        have hh : (ContinuousLinearMap.id ℝ X - D) (v - v') =
            (ContinuousLinearMap.id ℝ X - D) 0 := by
          have hz'' : v - v' - A (0, v - v') = 0 := congrArg Prod.snd hz'
          have heD : A (0, v - v') = D (v - v') :=
            congrArg (fun L : X →L[ℝ] X => L (v - v')) hD
          rw [heD] at hz''
          simpa only [map_zero] using hz''
        have hv : v = v' := sub_eq_zero.mp (hinj D hd' hh)
        exact congrArg (Prod.mk s) hv
      have hgi := hInv hfa hfi hfinj hfg
      have hwz : f w = z := hfg z
      rw [hwz] at hgi
      exact hgi.snd.contDiffWithinAt
    let M : Matrix (Fin m) (Fin m) ℝ → X →L[ℝ] X :=
      fun A => LinearMap.toContinuousLinearMap A.mulVecLin
    have hHsym (t : ℝ) (y : X) (j k : Fin m) : H t y j k = H t y k j := by
      have h₂ : ContDiffAt ℝ (2 : WithTop ENat) (U t) y :=
        (hUs' t).contDiffAt.of_le (show ((2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat) from
          WithTop.coe_le_coe.mpr le_top)
      have hs := h₂.isSymmSndFDerivAt (by simp)
      simpa only [H, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        using hs (e j) (e k)
    have hdp (t : ℝ) (y : X) : HasFDerivAt (p t) (M (H t y)) y := by
      have hf : ContDiff ℝ n (fderiv ℝ (U t)) := (hUs' t).fderiv_right (by simp [n])
      have hd := (hf.differentiable (by simp [n]) y).hasFDerivAt
      have hj (j : Fin m) := hd.clm_apply (hasFDerivAt_const (c := e j) y)
      have hh := hasFDerivAt_pi.mpr hj
      have heq : M (H t y) = ContinuousLinearMap.pi (fun j =>
          (fderiv ℝ (U t) y).comp (0 : X →L[ℝ] X) +
          (fderiv ℝ (fderiv ℝ (U t)) y).flip (e j)) := by
        apply ContinuousLinearMap.ext
        intro v
        funext j
        change (H t y).mulVec v j = (fderiv ℝ (U t) y) 0 +
          (fderiv ℝ (fderiv ℝ (U t)) y v) (e j)
        rw [map_zero, zero_add]
        have hv : (∑ k : Fin m, v k • e k) = v := by
          ext k
          simp [e, Pi.single_apply, Finset.sum_apply]
        conv_rhs => rw [← hv]
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_comm (v k), hHsym t y j k]
        simp [H, iteratedFDeriv_two_apply]
      rw [heq]
      exact hh
    have hDdiag (t : ℝ) (y : X) : Ptau t y = Matrix.diagonal (fun j => p t y j + tau) := by
      ext j k
      by_cases he : j = k
      · subst k; simp [Ptau, P, I]
      · simp [Ptau, P, I, Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]
    have hDinv (t : ℝ) (y : X) : (Ptau t y)⁻¹ =
        Matrix.diagonal (fun j => (p t y j + tau)⁻¹) := by
      rw [hDdiag, Matrix.inv_diagonal]
      have hunit : IsUnit (fun j : Fin m => p t y j + tau) := by
        rw [Pi.isUnit_iff]
        exact fun j => (add_pos (hp t y j) htau).ne'.isUnit
      apply congrArg Matrix.diagonal
      funext j
      have hu := congrFun hunit.unit_spec j
      have hinv := congrFun (Units.inv_mul hunit.unit) j
      have hne := (add_pos (hp t y j) htau).ne'
      rw [← hunit.unit_spec, Ring.inverse_unit]
      change (↑(hunit.unit⁻¹) : Fin m → ℝ) j = ((↑hunit.unit : Fin m → ℝ) j)⁻¹
      rw [hu]
      have hh : (↑(hunit.unit⁻¹) : Fin m → ℝ) j * (p t y j + tau) = 1 := by
        simpa only [Pi.mul_apply, Pi.one_apply, hu] using hinv
      exact (eq_div_iff hne).mpr hh |>.trans (one_div _)
    let Cmat (t : ℝ) (y : X) := lam • ((Ptau t y)⁻¹ * H t y)
    let Amat (t : ℝ) (y : X) := I - Cmat t y
    let J (t : ℝ) (x : X) := (Amat t (Y t x))⁻¹
    have hdc (t : ℝ) (y : X) : HasFDerivAt (correction t) (M (Cmat t y)) y := by
      apply hasFDerivAt_pi'.mpr
      intro j
      have hj := hasFDerivAt_pi'.mp (hdp t y) j
      have hpos := add_pos (hp t y j) htau
      have hlog := (((hj.add_const tau).const_mul beta).log (mul_pos hbeta hpos).ne').const_mul lam
      convert hlog using 1
      apply ContinuousLinearMap.ext
      intro v
      change (Cmat t y).mulVec v j = lam * ((beta * (p t y j + tau))⁻¹ *
        (beta * (H t y).mulVec v j))
      dsimp only [Cmat]
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hDinv]
      change lam * (Matrix.diagonal (fun k => (p t y k + tau)⁻¹)).mulVec ((H t y).mulVec v) j = _
      rw [Matrix.mulVec_diagonal]
      field_simp [hbeta.ne', hpos.ne']
    have hMa (t : ℝ) (y : X) : M (Amat t y) = ContinuousLinearMap.id ℝ X - M (Cmat t y) := by
      apply ContinuousLinearMap.ext
      intro v
      change (I - Cmat t y).mulVec v = v - (Cmat t y).mulVec v
      rw [Matrix.sub_mulVec, show I = 1 from rfl, Matrix.one_mulVec]
    have hAinj (t : ℝ) (y : X) : Function.Injective (M (Amat t y)) := by
      rw [hMa]
      exact hinj _ ((hdc t y).le_of_lipschitz (hLip t))
    have hMYunit (t : ℝ) (x : X) :
        HasFDerivAt (Y t) (M (J t x)) x ∧ IsUnit (Amat t (Y t x)) := by
      let y := Y t x
      let A := Amat t y
      let L := fderiv ℝ (Y t) x
      let f : X → X := fun y => y - correction t y
      have hL : HasFDerivAt (Y t) L x :=
        ((hYs t).differentiable (by simp [n]) x).hasFDerivAt
      have hf : HasFDerivAt f (M A) y := by
        rw [show M A = _ from hMa t y]
        exact (hasFDerivAt_id y).sub (hdc t y)
      have hcomp : HasFDerivAt (id : X → X) ((M A).comp L) x := by
        have heq : f ∘ Y t = id := funext (hback t)
        rw [← heq]
        exact hf.comp x hL
      have hright : (M A).comp L = ContinuousLinearMap.id ℝ X :=
        hcomp.fderiv.symm.trans (hasFDerivAt_id x).fderiv
      let D : Matrix (Fin m) (Fin m) ℝ := fun j k => L (e k) j
      have hcol (N : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) (j : Fin m) :
          N.mulVec (e k) j = N j k := by
        simp [e, Matrix.mulVec_single, Matrix.col]
      have hAD : A * D = 1 := by
        ext j k
        rw [← hcol (A * D), ← Matrix.mulVec_mulVec, ← hcol (1 : Matrix (Fin m) (Fin m) ℝ),
          Matrix.one_mulVec]
        have hD : D.mulVec (e k) = L (e k) := funext (fun j => hcol D k j)
        rw [hD]
        exact congrArg (fun Q : X →L[ℝ] X => Q (e k) j) hright
      have hunit : IsUnit A.det := by
        have hdet := congrArg Matrix.det hAD
        rw [Matrix.det_mul, Matrix.det_one] at hdet
        exact (show A.det ≠ 0 by intro hz; rw [hz, zero_mul] at hdet; exact zero_ne_one hdet).isUnit
      have hAinv := Matrix.mul_nonsing_inv A hunit
      have hLJ : L = M (J t x) := by
        apply ContinuousLinearMap.ext
        intro v
        apply hAinj t y
        change A.mulVec (L v) = A.mulVec (A⁻¹.mulVec v)
        rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
        exact congrArg (fun Q : X →L[ℝ] X => Q v) hright
      refine ⟨?_, (Matrix.isUnit_iff_isUnit_det A).mpr hunit⟩
      rwa [hLJ] at hL
    have hMY (t : ℝ) (x : X) : HasFDerivAt (Y t) (M (J t x)) x :=
      (hMYunit t x).1
    have hAunit (t : ℝ) (y : X) : IsUnit (Amat t y) := by
      have he : Y t (y - correction t y) = y := by
        symm
        apply hYuniq
        abel
      simpa only [he] using (hMYunit t (y - correction t y)).2
    have hDunit (t : ℝ) (y : X) : IsUnit (Ptau t y).det := by
      rw [hDdiag, Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.mpr (fun j _ => (add_pos (hp t y j) htau).ne')).isUnit
    have hAJ (t : ℝ) (x : X) : Amat t (Y t x) * J t x = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hAunit t _))
    have hJdefect (t : ℝ) (x : X) :
        J t x - I = lam • ((Ptau t (Y t x) - lam • H t (Y t x))⁻¹ * H t (Y t x)) := by
      let y := Y t x
      let D := Ptau t y
      let Q := D - lam • H t y
      have hQ : Q = D * Amat t y := by
        change D - lam • H t y = D * (1 - lam • (D⁻¹ * H t y))
        rw [Matrix.mul_sub, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv D (hDunit t y), one_mul]
      have hQu : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp
        (hQ ▸ ((Matrix.isUnit_iff_isUnit_det D).mpr (hDunit t y)).mul (hAunit t y))
      have hQJ : Q * J t x = D := by rw [hQ, Matrix.mul_assoc, hAJ, mul_one]
      have hdiff : Q * (J t x - I) = lam • H t y := by
        rw [Matrix.mul_sub, hQJ, show I = 1 from rfl, mul_one]
        change D - (D - lam • H t y) = _
        abel
      have he := congrArg (fun N : Matrix (Fin m) (Fin m) ℝ => Q⁻¹ * N) hdiff
      change Q⁻¹ * (Q * (J t x - I)) = Q⁻¹ * (lam • H t y) at he
      rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQu, one_mul, Matrix.mul_smul] at he
    let logg (s : ℝ) := Real.log (beta * (s + tau))
    let primitive (v : ℝ) := ∫ s in (0 : ℝ)..v, logg s
    have hprimitive (v : ℝ) (hv : 0 ≤ v) : HasDerivAt primitive (logg v) v := by
      have hpos (s : ℝ) (hs : -tau < s) : 0 < beta * (s + tau) :=
        mul_pos hbeta (by linarith)
      have hcont (s : ℝ) (hs : s ∈ Set.Ioi (-tau)) : ContinuousAt logg s := by
        have hf : Continuous (fun z : ℝ => beta * (z + tau)) := by fun_prop
        exact hf.continuousAt.log (hpos s hs).ne'
      have hv' : v ∈ Set.Ioi (-tau) := by show -tau < v; linarith
      have hI : Set.uIcc 0 v ⊆ Set.Ioi (-tau) := by
        rw [Set.uIcc_of_le hv]
        intro s hs
        exact (neg_neg_of_pos htau).trans_le hs.1
      apply intervalIntegral.integral_hasDerivAt_right
      · apply ContinuousOn.intervalIntegrable
        intro s hs
        exact (hcont s (hI hs)).continuousWithinAt
      · exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hcont v hv'
      · exact hcont v hv'
    have hUapply (t : ℝ) (y v : X) :
        fderiv ℝ (U t) y v = ∑ j : Fin m, p t y j * v j := by
      have hv : (∑ j : Fin m, v j • e j) = v := by
        ext j
        simp [e, Pi.single_apply, Finset.sum_apply]
      conv_lhs => rw [← hv]
      simp only [map_sum, map_smul, smul_eq_mul, p]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    let u (t : ℝ) (x : X) :=
      U t (Y t x) + (∑ j : Fin m, p t (Y t x) j * (x j - Y t x j)) +
        lam * Phi (p t (Y t x))
    let grad (v : X) : X →L[ℝ] ℝ := ∑ j : Fin m, v j • ContinuousLinearMap.proj j
    have hgrad (v w : X) : grad v w = ∑ j : Fin m, v j * w j := by
      dsimp only [grad]
      rw [ContinuousLinearMap.sum_apply]
      exact Finset.sum_congr rfl (fun j _ => rfl)
    have huS (t : ℝ) (x : X) : HasFDerivAt (u t) (grad (p t (Y t x))) x := by
      let y := Y t x
      let DY := M (J t x)
      let DP := (M (H t y)).comp DY
      have hy : HasFDerivAt (Y t) DY x := hMY t x
      have hpdy : HasFDerivAt (fun z => p t (Y t z)) DP x := by
        simpa only [Function.comp_def] using (hdp t y).comp x hy
      have hUdy := (((hUs' t).differentiable (by simp) y).hasFDerivAt).comp x hy
      let A (j : Fin m) : X →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp DP
      let D (j : Fin m) : X →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp DY
      have hAj (j : Fin m) : HasFDerivAt (fun z => p t (Y t z) j) (A j) x :=
        hasFDerivAt_pi'.mp hpdy j
      have hDj (j : Fin m) : HasFDerivAt (fun z => Y t z j) (D j) x :=
        hasFDerivAt_pi'.mp hy j
      have hlin (j : Fin m) : HasFDerivAt (fun z => p t (Y t z) j * (z j - Y t z j))
          (p t y j • (ContinuousLinearMap.proj j - D j) + (x j - y j) • A j) x :=
        (hAj j).mul ((ContinuousLinearMap.proj j).hasFDerivAt.sub (hDj j))
      have hph (j : Fin m) : HasFDerivAt (fun z => primitive (p t (Y t z) j))
          (logg (p t y j) • A j) x :=
        by simpa only [Function.comp_def] using
          (hprimitive _ (hp t y j).le).comp_hasFDerivAt x (hAj j)
      have hsum := HasFDerivAt.sum (u := Finset.univ) (fun j _ => hlin j)
      have hpsum := HasFDerivAt.sum (u := Finset.univ) (fun j _ => hph j)
      have hfull := (hUdy.add hsum).add (hpsum.const_mul lam)
      convert hfull using 1
      · funext z
        simp only [u, Phi, primitive, logg, Pi.add_apply, Finset.sum_apply, Function.comp_apply]
      apply ContinuousLinearMap.ext
      intro v
      rw [hgrad]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply]
      rw [hUapply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hbackj : x j - y j + lam * logg (p t y j) = 0 := by
        have hyj := congrFun (hYeq t x) j
        change y j = x j + lam * logg (p t y j) at hyj
        linarith
      change p t y j * v j = p t y j * DY v j +
        (p t y j * (v j - DY v j) + (x j - y j) * A j v) +
        lam * (logg (p t y j) * A j v)
      linear_combination -A j v * hbackj
    let D2u (t : ℝ) (x : X) : Matrix (Fin m) (Fin m) ℝ :=
      fun j k => iteratedFDeriv ℝ 2 (u t) x ![e j, e k]
    have hgradBasis (v : X) (k : Fin m) : grad v (e k) = v k := by
      rw [hgrad]
      simp [e, Pi.single_apply]
    have hD2u (t : ℝ) (x : X) : D2u t x = H t (Y t x) * J t x := by
      apply Matrix.ext
      intro j k
      change iteratedFDeriv ℝ 2 (u t) x ![e j, e k] = (H t (Y t x) * J t x) j k
      let Lco : X →L[ℝ] X := M (H t (Y t x))
      let Lci : X →L[ℝ] X := M (J t x)
      let D : X →L[ℝ] X := Lco.comp Lci
      have hpd : HasFDerivAt (fun z => p t (Y t z)) D x := by
        have ho : HasFDerivAt (p t) Lco (Y t x) := hdp t (Y t x)
        have hi : HasFDerivAt (Y t) Lci x := hMY t x
        simpa only [Function.comp_def] using ho.comp x hi
      have hcs : ContDiff ℝ n (fun z => grad (p t (Y t z))) := by
        dsimp only [grad]
        fun_prop
      have hfEq : fderiv ℝ (u t) = fun z => grad (p t (Y t z)) :=
        funext fun z => (huS t z).fderiv
      have hfd : DifferentiableAt ℝ (fderiv ℝ (u t)) x := by
        rw [hfEq]
        exact hcs.differentiable (by simp [n]) x
      have hU2 : ContDiff ℝ (2 : WithTop ENat) (u t) := by
        change ContDiff ℝ ((1 : WithTop ENat) + 1) (u t)
        refine contDiff_succ_iff_fderiv.mpr ⟨fun z => (huS t z).differentiableAt, by simp, ?_⟩
        rw [hfEq]
        exact hcs.of_le (show ((1 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat) from
          WithTop.coe_le_coe.mpr le_top)
      have hs := (hU2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
      have hrev := hasFDerivAt_pi'.mp hpd j
      have heq' : (fun z => (fderiv ℝ (u t) z) (e j)) = fun z => p t (Y t z) j := by
        funext z
        rw [(huS t z).fderiv, hgradBasis]
      have hd' := hrev.fderiv
      rw [← heq'] at hd'
      have hh' := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (c := e j) x)
      have he := hh'.fderiv.symm.trans hd'
      rw [ContinuousLinearMap.comp_zero, zero_add] at he
      have hfinal : (fderiv ℝ (fderiv ℝ (u t)) x (e k)) (e j) =
          (H t (Y t x)).mulVec ((J t x).mulVec (e k)) j := by
        have heval := congrArg (fun L : X →L[ℝ] ℝ => L (e k)) he
        exact heval
      rw [iteratedFDeriv_two_apply]
      change (fderiv ℝ (fderiv ℝ (u t)) x (e j)) (e k) = _
      rw [hs (e j) (e k), hfinal, Matrix.mulVec_mulVec]
      calc
        (H t (Y t x) * J t x).mulVec (e k) j =
            (H t (Y t x) * J t x).col k j := by
          change (H t (Y t x) * J t x).mulVec (Pi.single k (1 : ℝ)) j = _
          rw [Matrix.mulVec_single]
          simp
        _ = _ := rfl
    have hut (t : ℝ) (ht : 0 < t) (x : X) :
        HasDerivAt (fun s => u s x) (Matrix.trace (Omega * H t (Y t x)) / 2) t := by
      let y := Y t x
      let path : ℝ → ℝ × X := fun s => (s, Y s x)
      have hpS : ContDiffAt ℝ n path t := by
        have hx : ContDiff ℝ n (fun s : ℝ => (s, x)) := by fun_prop
        have hz : (t, x) ∈ S := ⟨ht, Set.mem_univ _⟩
        have hy := (hYj.contDiffAt (hS.mem_nhds hz)).comp t hx.contDiffAt
        exact contDiffAt_id.prodMk hy
      have hpath := (hpS.differentiableAt (by simp [n])).hasDerivAt
      let v := deriv (fun s => Y s x) t
      have hpath' : HasDerivAt path (1, v) t := by
        have hy : DifferentiableAt ℝ (fun s => Y s x) t := by
          have hh := ((ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivAt t hpath)
          exact hh.differentiableAt
        exact (hasDerivAt_id t).prodMk hy.hasDerivAt
      let W : ℝ × X → ℝ := fun z => U z.1 z.2
      let L := fderiv ℝ W (t, y)
      have hw : (t, y) ∈ S := ⟨ht, Set.mem_univ _⟩
      have hL : HasFDerivAt W L (t, y) :=
        ((hUjoint'.contDiffAt (hS.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      have htime : L (1, (0 : X)) = Matrix.trace (Omega * H t y) / 2 := by
        have hline : HasDerivAt (fun s : ℝ => (s, y)) (1, (0 : X)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
        have hh := hL.comp_hasDerivAt t hline
        exact hh.deriv.symm.trans (hheat' t ht y).deriv
      have hspace : L (0, v) = ∑ j : Fin m, p t y j * v j := by
        have hline : HasFDerivAt (fun a : X => (t, a)) (ContinuousLinearMap.inr ℝ ℝ X) y := by
          convert (hasFDerivAt_const (c := t) y).prodMk (hasFDerivAt_id y) using 1
        have hh := (hL.comp y hline).fderiv
        have he : fderiv ℝ (U t) y = L.comp (ContinuousLinearMap.inr ℝ ℝ X) := by
          simpa only [Function.comp_def, W] using hh
        rw [← show (L.comp (ContinuousLinearMap.inr ℝ ℝ X)) v = L (0, v) from rfl, ← he, hUapply]
      have hW := hL.comp_hasDerivAt t hpath'
      let a (j : Fin m) := fderiv ℝ (fun z : ℝ × X => p z.1 z.2 j) (t, y) (1, v)
      have hpd (j : Fin m) : HasDerivAt (fun s => p s (Y s x) j) (a j) t := by
        have hpc := (contDiffOn_pi.mp hpJ j).contDiffAt (hS.mem_nhds hw)
        have hf := (hpc.differentiableAt (by simp [n])).hasFDerivAt
        simpa only [Function.comp_def, path] using hf.comp_hasDerivAt t hpath'
      have hv (j : Fin m) : HasDerivAt (fun s => Y s x j) (v j) t := by
        exact (ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivAt t
          (((ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivAt t hpath'))
      have hlin (j : Fin m) : HasDerivAt (fun s => p s (Y s x) j * (x j - Y s x j))
          (a j * (x j - y j) + p t y j * (0 - v j)) t :=
        (hpd j).mul ((hasDerivAt_const t (x j)).sub (hv j))
      have hph (j : Fin m) := (hprimitive _ (hp t y j).le).comp t (hpd j)
      have hds := HasDerivAt.sum (u := Finset.univ) (fun j _ => hlin j)
      have hdP := HasDerivAt.sum (u := Finset.univ) (fun j _ => hph j)
      have hf := (hW.add hds).add (hdP.const_mul lam)
      convert hf using 1
      · funext s
        simp only [u, W, path, Phi, primitive, logg, Pi.add_apply, Finset.sum_apply, Function.comp_apply]
      change Matrix.trace (Omega * H t y) / 2 = L (1, v) + _ + _
      rw [show ((1, v) : ℝ × X) = (1, 0) + (0, v) by simp, map_add, htime, hspace]
      simp only [zero_sub]
      rw [Finset.mul_sum]
      apply Eq.symm
      rw [add_assoc, add_assoc, add_eq_left, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j hj
      have hyj := congrFun (hYeq t x) j
      change y j = x j + lam * logg (p t y j) at hyj
      change p t y j * v j + ((a j * (x j - y j) + p t y j * -v j) +
        lam * (logg (p t y j) * a j)) = 0
      linear_combination -a j * hyj
    have hJrow (t : ℝ) (x : X) (j : Fin m) :
        (∑ k : Fin m, |(J t x - I) j k|) ≤ (1 : ℝ) / 2 := by
      let y := Y t x
      let N := J t x - I
      have hlip : LipschitzWith (3 / 2 : NNReal) (Y t) := by
        apply LipschitzWith.of_dist_le_mul
        intro a b
        simpa only [dist_eq_norm] using hYlip t a b
      have hJnorm : ‖M (J t x)‖ ≤ (3 / 2 : ℝ) := (hMY t x).le_of_lipschitz hlip
      have hCnorm : ‖M (Cmat t y)‖ ≤ (1 / 3 : ℝ) := (hdc t y).le_of_lipschitz (hLip t)
      have hN : N = Cmat t y * J t x := by
        have h := hAJ t x
        change (1 - Cmat t y) * J t x = 1 at h
        rw [Matrix.sub_mul, one_mul] at h
        change J t x - 1 = _
        exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
      let w : X := fun k => if 0 ≤ N j k then 1 else -1
      have hw : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun k => by
        simp only [w]; split <;> simp)
      have hJw : ‖M (J t x) w‖ ≤ (3 / 2 : ℝ) := by
        calc
          _ ≤ ‖M (J t x)‖ * ‖w‖ := (M (J t x)).le_opNorm w
          _ ≤ (3 / 2 : ℝ) * 1 := mul_le_mul hJnorm hw (norm_nonneg _) (by norm_num)
          _ = _ := mul_one _
      have hNw : ‖N.mulVec w‖ ≤ (1 : ℝ) / 2 := by
        rw [hN, ← Matrix.mulVec_mulVec]
        change ‖M (Cmat t y) (M (J t x) w)‖ ≤ _
        exact ((M (Cmat t y)).le_opNorm _).trans
          ((mul_le_mul hCnorm hJw (norm_nonneg _) (by norm_num)).trans (by norm_num))
      have hsum : N.mulVec w j = ∑ k : Fin m, |N j k| := by
        change (∑ k : Fin m, N j k * w k) = _
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [w]
        split <;> rename_i h
        · rw [abs_of_nonneg h, mul_one]
        · rw [abs_of_neg (lt_of_not_ge h)]
          ring
      change (∑ k : Fin m, |N j k|) ≤ _
      rw [← hsum]
      have hcoord := norm_le_pi_norm (N.mulVec w) j
      rw [Real.norm_eq_abs] at hcoord
      exact (le_abs_self _).trans (hcoord.trans hNw)
    have hHsymm (t : ℝ) (y : X) : (H t y).IsSymm :=
      Matrix.IsSymm.ext fun j k => hHsym t y k j
    have hKsymm (t : ℝ) (y : X) : (K t y).IsSymm := by
      have hq : ContDiff ℝ n (q t) := by
        dsimp only [q]
        fun_prop
      have hq2 : ContDiffAt ℝ (2 : WithTop ENat) (q t) y :=
        hq.contDiffAt.of_le (show ((2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat) from
          WithTop.coe_le_coe.mpr le_top)
      have hDsym : (Dq2 t y).IsSymm := by
        apply Matrix.IsSymm.ext
        intro j k
        change iteratedFDeriv ℝ 2 (q t) y ![e k, e j] =
          iteratedFDeriv ℝ 2 (q t) y ![e j, e k]
        simp only [iteratedFDeriv_two_apply]
        exact hq2.isSymmSndFDerivAt (by simp) (e k) (e j)
      have hP : (P t y).IsSymm := by
        apply Matrix.IsSymm.ext
        intro j k
        by_cases he : j = k
        · subst k; rfl
        · simp [P, Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ (Ne.symm he)]
      change ((2 : ℝ) • (H t y * (P t y)⁻¹ * H t y) - Dq2 t y).transpose = _
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        show (H t y).transpose = H t y from hHsymm t y,
        show ((P t y)⁻¹).transpose = (P t y)⁻¹ from hP.inv,
        show (Dq2 t y).transpose = Dq2 t y from hDsym, ← Matrix.mul_assoc]
    have hratio (t : ℝ) (y z : X) (j : Fin m) :
        Real.exp (-3 * ‖z - y‖ / ell) ≤ p t z j / p t y j ∧
          p t z j / p t y j ≤ Real.exp (3 * ‖z - y‖ / ell) := by
      have hh := (hface t y).2.2.2.2.2 (z - y) j
      change Real.exp (-(3 * ‖z - y‖ / ell)) ≤ p t (y + (z - y)) j / p t y j ∧
        p t (y + (z - y)) j / p t y j ≤ Real.exp (3 * ‖z - y‖ / ell) at hh
      rw [show y + (z - y) = z by abel] at hh
      simpa only [neg_mul, neg_div] using hh
    have hKnear (t : ℝ) (y z : X) (hz : ‖z - y‖ ≤ ell / 10000) (v : X) :
        quad (K t z) v ≤ 2 * quad (K t y) v := by
      have hh : quad (K t (y + (z - y))) v ≤ 2 * quad (K t y) v :=
        ((hface t y).2.2.2.2.1 (z - y) hz v).1
      rwa [show y + (z - y) = z by abel] at hh
    have hthird (t : ℝ) (y a d f : X) :
        HasFDerivAt (fun z => (fderiv ℝ (fderiv ℝ (U t)) z a) d)
          ((ContinuousLinearMap.apply ℝ ℝ d).comp
            ((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) a).comp
              (fderiv ℝ (fderiv ℝ (fderiv ℝ (U t))) y))) y ∧
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (U t))) y f a) d =
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (U t))) y a d) f := by
      let L := fderiv ℝ (U t)
      let D := fderiv ℝ L
      have hL : ContDiff ℝ n L := (hUs' t).fderiv_right (by simp [n])
      have hD : ContDiff ℝ n D := hL.fderiv_right (by simp [n])
      let E (a d : X) : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ d).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) a)
      have hE (a d : X) : HasFDerivAt (fun z => D z a d) ((E a d).comp (fderiv ℝ D y)) y := by
        have hh := (E a d).hasFDerivAt.comp y ((hD.differentiable (by simp [n]) y).hasFDerivAt)
        simpa only [Function.comp_def] using hh
      refine ⟨hE a d, ?_⟩
      have hL2 : ContDiffAt ℝ (2 : WithTop ENat) L y :=
        hL.contDiffAt.of_le (show ((2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat) from
          WithTop.coe_le_coe.mpr le_top)
      have hs := hL2.isSymmSndFDerivAt (by simp) f a
      change (fderiv ℝ D y f a) d = (fderiv ℝ D y a d) f
      calc
        _ = (fderiv ℝ D y a f) d := congrArg (fun G : X →L[ℝ] ℝ => G d) hs
        _ = _ := by
          have hf : (fun z => D z f d) = (fun z => D z d f) := by
            funext z
            have h₂ : ContDiffAt ℝ (2 : WithTop ENat) (U t) z :=
              (hUs' t).contDiffAt.of_le (show ((2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat) from
                WithTop.coe_le_coe.mpr le_top)
            exact h₂.isSymmSndFDerivAt (by simp) f d
          have hh := (hE f d).fderiv
          rw [hf, (hE d f).fderiv] at hh
          exact congrArg (fun G : X →L[ℝ] ℝ => G a) hh.symm
    have hsecondp (t : ℝ) (y w v : X) (j : Fin m) :
        iteratedFDeriv ℝ 2 (fun z => p t z j) y ![w, v] =
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (U t))) y w v) (e j) := by
      let L := fderiv ℝ (U t)
      let D := fderiv ℝ L
      let E := ContinuousLinearMap.apply ℝ ℝ (e j)
      have hLs : ContDiff ℝ n L := (hUs' t).fderiv_right (by simp [n])
      have hDs : ContDiff ℝ n D := hLs.fderiv_right (by simp [n])
      have hEq : fderiv ℝ (fun z => p t z j) = fun z => E.comp (D z) := by
        funext z
        have hh := E.hasFDerivAt.comp z ((hLs.differentiable (by simp [n]) z).hasFDerivAt)
        exact hh.fderiv
      have hcomp := (hthird t y v (e j) w).1
      have hpV : (fun z => fderiv ℝ (fun z => p t z j) z v) =
          fun z => D z v (e j) := by
        funext z
        rw [hEq]
        rfl
      have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun z => p t z j)) y := by
        have hs : ContDiff ℝ n (fun z => p t z j) := contDiff_pi.mp (hps t) j
        have hh : ContDiff ℝ n (fderiv ℝ (fun z => p t z j)) := hs.fderiv_right (by simp [n])
        exact hh.differentiable (by simp [n]) y
      have heval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y hdiff.hasFDerivAt
      have heval' : HasFDerivAt (fun z => D z v (e j))
          ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (fun z => p t z j)) y)) y := by
        rw [← hpV]
        have hx := heval
        simpa only [Function.comp_def] using hx
      have he := congrArg (fun G : X →L[ℝ] ℝ => G w) (heval'.fderiv.symm.trans hcomp.fderiv)
      rw [iteratedFDeriv_two_apply]
      exact he
    have hbilH (t : ℝ) (y w v : X) :
        dotProduct w ((H t y).mulVec v) = (fderiv ℝ (fderiv ℝ (U t)) y w) v := by
      have hcoord (j : Fin m) : (H t y).mulVec v j =
          (fderiv ℝ (fderiv ℝ (U t)) y v) (e j) := by
        have hA := hasFDerivAt_pi'.mp (hdp t y) j
        have hL : ContDiff ℝ n (fderiv ℝ (U t)) := (hUs' t).fderiv_right (by simp [n])
        have hB := (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp y
          ((hL.differentiable (by simp [n]) y).hasFDerivAt)
        exact congrArg (fun G : X →L[ℝ] ℝ => G v) (hA.fderiv.symm.trans hB.fderiv)
      have h₂ : ContDiffAt ℝ (2 : WithTop ENat) (U t) y :=
        (hUs' t).contDiffAt.of_le (show ((2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat) from
          WithTop.coe_le_coe.mpr le_top)
      rw [h₂.isSymmSndFDerivAt (by simp) w v]
      let G := fderiv ℝ (fderiv ℝ (U t)) y v
      change (∑ j : Fin m, w j * (H t y).mulVec v j) = G w
      have hw : (∑ j : Fin m, w j • e j) = w := by
        ext j
        simp [e, Pi.single_apply, Finset.sum_apply]
      conv_rhs => rw [← hw]
      simp only [map_sum, map_smul, smul_eq_mul, hcoord]
      rfl
    have hnearH (t : ℝ) (y z : X) (hz : ‖z - y‖ ≤ ell / 10000) (w v : X) :
        |dotProduct w ((H t z - H t y).mulVec v)| ≤
          ‖z - y‖ * (quad (K t y) w + quad (K t y) v) := by
      let d := z - y
      let path (s : ℝ) : X := y + s • d
      let G (s : ℝ) := (fderiv ℝ (fderiv ℝ (U t)) (path s) w) v
      let G' (s : ℝ) := ∑ j : Fin m, d j * iteratedFDeriv ℝ 2
        (fun a => p t a j) (path s) ![w, v]
      have hG (s : ℝ) : HasDerivAt G (G' s) s := by
        have hpath : HasDerivAt path d s := by
          simpa only [one_smul] using (((hasDerivAt_id s).smul_const d).const_add y)
        have hh := ((hthird t (path s) w v d).1).comp_hasDerivAt s hpath
        have he : (fderiv ℝ (fderiv ℝ (fderiv ℝ (U t))) (path s) d w) v = G' s := by
          rw [(hthird t (path s) w v d).2]
          dsimp only [G']
          simp only [hsecondp]
          let L := (fderiv ℝ (fderiv ℝ (fderiv ℝ (U t))) (path s) w) v
          change L d = ∑ j : Fin m, d j * L (e j)
          have hd : (∑ j : Fin m, d j • e j) = d := by
            ext j
            simp [e, Pi.single_apply, Finset.sum_apply]
          conv_lhs => rw [← hd]
          simp only [map_sum, map_smul, smul_eq_mul]
        rw [← he]
        simpa only [Function.comp_def] using hh
      have hnonneg (a : X) : 0 ≤ quad (K t y) a :=
        (henergy t y a).1.trans (henergy t y a).2.1
      have hB' (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
          ‖G' s‖ ≤ ‖d‖ * (quad (K t y) w + quad (K t y) v) := by
        have hn : ‖path s - y‖ ≤ ‖d‖ := by
          change ‖(y + s • d) - y‖ ≤ ‖d‖
          rw [show y + s • d - y = s • d by abel, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hs.1]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg d)
        have hkw := hKnear t y (path s) (hn.trans hz) w
        have hkv := hKnear t y (path s) (hn.trans hz) v
        have hw0 := (henergy t (path s) w).1.trans (henergy t (path s) w).2.1
        have hv0 := (henergy t (path s) v).1.trans (henergy t (path s) v).2.1
        have hr : Real.sqrt (quad (K t (path s)) w * quad (K t (path s)) v) ≤
            quad (K t y) w + quad (K t y) v := by
          apply Real.sqrt_le_iff.mpr
          refine ⟨add_nonneg (hnonneg w) (hnonneg v), ?_⟩
          have hh := mul_le_mul hkw hkv hv0 (mul_nonneg (by norm_num) (hnonneg w))
          nlinarith [sq_nonneg (quad (K t y) w - quad (K t y) v)]
        have hmixed : (∑ j : Fin m, |iteratedFDeriv ℝ 2 (fun a => p t a j)
            (path s) ![w, v]|) ≤ _ := (hface t (path s)).2.2.2.1 w v
        rw [Real.norm_eq_abs]
        dsimp only [G']
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ j : Fin m, ‖d‖ * |iteratedFDeriv ℝ 2 (fun a => p t a j) (path s) ![w, v]| := by
            apply Finset.sum_le_sum
            intro j hj
            rw [abs_mul]
            have hdj := norm_le_pi_norm d j
            rw [Real.norm_eq_abs] at hdj
            exact mul_le_mul_of_nonneg_right hdj (abs_nonneg _)
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hmixed.trans hr) (norm_nonneg d)
      have hbnd := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s _ => (hG s).hasDerivWithinAt) hB' 1 ⟨by norm_num, le_rfl⟩
      have h0 : path 0 = y := by simp [path]
      have h1 : path 1 = z := by dsimp [path]; rw [one_smul]; dsimp [d]; abel
      change ‖G 1 - G 0‖ ≤ _ at hbnd
      dsimp only [G] at hbnd
      rw [h0, h1, ← hbilH, ← hbilH, Real.norm_eq_abs, sub_zero, mul_one] at hbnd
      simpa only [Matrix.sub_mulVec, dotProduct_sub] using hbnd
    have hres (t : ℝ) := entropy_resolvent_curvature_bounds_f92833a2 m r hm' hr' R
      ell tau lam hell htau hlam (p t) (H t) (K t) (hp t) (hHsymm t) (hKsymm t)
      (hAunit t) (hrow t) (henergy t) (hratio t)
      (fun y z hz => ⟨hKnear t y z hz, hnearH t y z hz⟩)
    refine ⟨Y, hYcont.continuousOn, hYj.mono ?_, ?_, ?_⟩
    · intro z hz
      exact ⟨hb.trans_lt hz.1.1, Set.mem_univ _⟩
    · intro t ht
      refine ⟨hLip t, fun x => ⟨hYeq t x, hYuniq t x, hYbound t (hb.trans ht.1) x,
        hMY t x, hD2u t x, ?_, hJrow t x, (hres t).2.1 (Y t x), ?_⟩⟩
      · have hh : Matrix.trace (Omega * Itau t (Y t x)) / 2 ≤ traceTerm t (Y t x) ∧
            traceTerm t (Y t x) ≤ 2 * Matrix.trace (Omega * Itau t (Y t x)) := by
          simpa only [Itau, traceTerm, Omega, Matrix.mul_assoc] using (hres t).1 (Y t x)
        exact ⟨by convert hh.1 using 1 <;> ring, hh.2⟩
      · intro delta hδ hsmall x' v hx'
        change |quad (D2u t x' - D2u t x) v| ≤ 144 * delta * quad (K t (Y t x)) v
        rw [hD2u, hD2u]
        have hd := hYlip t x' x
        have hd' : ‖Y t x' - Y t x‖ ≤ 6 * delta := by linarith
        have hres' : |quad (H t (Y t x') * J t x' - H t (Y t x) * J t x) v| ≤
            24 * ‖Y t x' - Y t x‖ * quad (K t (Y t x)) v :=
          (hres t).2.2 (Y t x) (Y t x') (hd'.trans hsmall) v
        refine hres'.trans ?_
        have hn := (henergy t (Y t x) v).1.trans (henergy t (Y t x) v).2.1
        calc
          _ ≤ (24 * (6 * delta)) * quad (K t (Y t x)) v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num)) hn
          _ = _ := by ring
    · intro t ht x
      have hh := hut t (hb.trans_lt ht.1) x
      change HasDerivAt (fun s => u s x)
        ((1 / 2 : ℝ) * Matrix.trace (Omega * D2u t x) - (lam / 2) * traceTerm t (Y t x)) t
      convert hh using 1
      rw [hD2u]
      have hR : J t x = I + lam •
          ((Ptau t (Y t x) - lam • H t (Y t x))⁻¹ * H t (Y t x)) := by
        exact (sub_eq_iff_eq_add.mp (hJdefect t x)).trans (add_comm _ _)
      rw [hR]
      dsimp only [traceTerm]
      simp only [show I = 1 from rfl, Matrix.mul_add, mul_one, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      ring
  /- @proof-region region.target-node.session.6f3134dd5926a2b9 end -/

end Statlib.Imported

