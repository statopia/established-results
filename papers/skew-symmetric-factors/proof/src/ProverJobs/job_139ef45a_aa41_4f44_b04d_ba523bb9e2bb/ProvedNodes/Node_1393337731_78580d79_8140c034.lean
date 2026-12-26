import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ProvedNodes.Node_3261552040_628d093f_8d3cce4b
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ProvedNodes.Node_4009214408_e1dc029a_d7a390ac
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ProvedNodes.Node_718705025_325bbd61_f76d9a91
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_d7613c4983579c33b2c2

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb



open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported
open scoped ENNReal

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem secular_spectral_localization_78580d79 : ∀ (r : ℕ) (theta : Fin r → ℝ) (hOrder : Antitone theta)
    (hPositive : ∀ j : Fin r, 0 < theta j)
    (W : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ)
    (U : (n : ℕ) → Matrix (Fin n) (Fin (2 * r)) ℂ)
    (hW : ∀ n : ℕ, max 1 (2 * r) ≤ n → (W n).IsHermitian)
    (hU : ∀ n : ℕ, max 1 (2 * r) ≤ n → (U n).conjTranspose * U n = 1)
    (hNorm : Tendsto (fun n : ℕ => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (W n)‖) atTop (𝓝 (2 : ℝ))),
    let m : ℕ := (Finset.univ.filter (fun j : Fin r => 1 < theta j)).card
    let T : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
      Matrix.diagonal (fun i : Fin (2 * r) =>
        Complex.ofReal (Fin.append theta (fun j : Fin r => -theta j) (Fin.cast (Nat.two_mul r) i)))
    let H (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := W n + U n * T * (U n).conjTranspose
    let hT : T.IsHermitian := by
      simp [T, Matrix.isHermitian_diagonal_iff, IsSelfAdjoint, Complex.star_def]
    let hH (n : ℕ) (hn : max 1 (2 * r) ≤ n) : (H n).IsHermitian := by
      change (W n + U n * T * (U n).conjTranspose).conjTranspose =
        W n + U n * T * (U n).conjTranspose
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (hW n hn).eq, hT.eq, Matrix.mul_assoc]
    let eig (n j : ℕ) : ℝ :=
      if hn : max 1 (2 * r) ≤ n then
        if hj : j < n then
          (hH n hn).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨j, hj⟩)
        else 0
      else 0
    let empirical (n : ℕ) : Measure ℝ :=
      (↑n : ℝ≥0∞)⁻¹ • ∑ j : Fin n, Measure.dirac (eig n j.val)
    let muSC : Measure ℝ := Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let domain : Set ℂ := (Complex.ofReal '' Set.Icc (-2 : ℝ) 2)ᶜ
    let msc (z : ℂ) : ℂ := ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂muSC
    let F (z : ℂ) : ℂ := (1 + msc z • T).det
    
    
    let Fn (n : ℕ) (z : ℂ) : ℂ :=
      (1 + T * ((U n).conjTranspose *
        (W n - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * U n)).det
    (∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => ∫ x : ℝ, f x ∂(empirical n)) atTop
        (𝓝 (∫ x : ℝ, f x ∂muSC))) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ domain → TendstoUniformlyOn Fn F atTop K) →
    (∀ j : Fin r, j.val < m →
      Tendsto (fun n : ℕ => eig n j.val) atTop (𝓝 (theta j + 1 / theta j))) ∧
    (∀ k : ℕ, Tendsto (fun n : ℕ => eig n (m + k)) atTop (𝓝 (2 : ℝ))) := by
  /- @proof-region region.target-node.session.a9bfccad5f378e41 begin -/
  classical
  intro r theta hOrder hPositive W U hW hU hNorm m T H hT hH eig empirical muSC domain msc F Fn hWeak hUniform
  let rho (s : ℝ) : ℝ := s + 1 / s
  let supercritical : Set ℝ := Set.range theta ∩ Set.Ioi (1 : ℝ)
  have hEig (n : ℕ) (hn : max 1 (2 * r) ≤ n) (i : Fin n) :
      eig n i.val = (hH n hn).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
    dsimp only [eig]
    rw [dif_pos hn, dif_pos i.isLt]
  have hAnti (n : ℕ) (hn : max 1 (2 * r) ≤ n) : Antitone (fun i : Fin n => eig n i.val) := by
    intro i j hij
    change eig n j.val ≤ eig n i.val
    rw [hEig n hn i, hEig n hn j]
    exact (hH n hn).eigenvalues₀_antitone hij
  have hFprod (z : ℂ) : F z = Finset.univ.prod (fun j : Fin r =>
      (1 + (theta j : ℂ) * msc z) * (1 - (theta j : ℂ) * msc z)) := by
    let d : Fin (r + r) → ℂ := fun i => Complex.ofReal (Fin.append theta (fun j => -theta j) i)
    change (1 + msc z • Matrix.diagonal (fun i => d (Fin.cast (Nat.two_mul r) i))).det = _
    rw [← (Matrix.diagonal_one (n := Fin (2 * r)) (α := ℂ)), ← Matrix.diagonal_smul,
      Matrix.diagonal_add, Matrix.det_diagonal]
    rw [Finset.prod_mul_distrib]
    have hcast : (∏ i : Fin (2 * r), (1 + msc z * d (Fin.cast (Nat.two_mul r) i))) =
        ∏ i : Fin (r + r), (1 + msc z * d i) := by
      exact Equiv.prod_comp (Fin.castOrderIso (Nat.two_mul r)).toEquiv
        (fun i => 1 + msc z * d i)
    change (∏ i : Fin (2 * r), (1 + msc z * d (Fin.cast (Nat.two_mul r) i))) = _
    rw [hcast, Fin.prod_univ_add]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      dsimp only [d]
      rw [Fin.append_left, mul_comm (msc z)]
    · apply Finset.prod_congr rfl
      intro i hi
      dsimp only [d]
      rw [Fin.append_right]
      push_cast
      ring
  have hFdata : AnalyticOnNhd ℂ F domain ∧
      (Set.Ioi (2 : ℝ) ∩ {x : ℝ | F (x : ℂ) = 0} = rho '' supercritical) ∧
      (∀ s : ℝ, s ∈ supercritical → analyticOrderAt F (rho s : ℂ) =
        ((Finset.univ.filter (fun j : Fin r => theta j = s)).card : ENat)) ∧
      StrictMonoOn rho supercritical := by
    rw [show F = _ from funext hFprod]
    exact semicircle_secular_zeros_e1dc029a r theta hOrder hPositive
  have hDomain {a : ℝ} (ha : 2 < a) : {z : ℂ | a < z.re} ⊆ domain := by
    intro z hz
    change z ∉ Complex.ofReal '' Set.Icc (-2 : ℝ) 2
    rintro ⟨t, ht, rfl⟩
    change a < t at hz
    exact (not_lt_of_ge ht.2) (ha.trans hz)
  have hShiftUnitGen (n : ℕ) (hpos : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
      (hz : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) A‖ < z.re) :
      IsUnit (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    letI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
    have hout : z ∉ spectrum ℂ (e A) := by
      intro hzmem
      have hb := spectrum.norm_le_norm_of_mem hzmem
      have hr : z.re ≤ ‖z‖ := Complex.re_le_norm z
      exact (not_lt_of_ge (hr.trans hb)) hz
    have hu : IsUnit ((algebraMap ℂ _) z - e A) := by
      by_contra hh
      exact hout (spectrum.mem_iff.mpr hh)
    have hu' := hu.neg.map e.symm.toAlgEquiv.toMonoidHom
    simpa [e, Algebra.algebraMap_eq_smul_one, neg_sub] using hu'
  have hShiftUnit (n : ℕ) (hn : max 1 (2 * r) ≤ n) (z : ℂ)
      (hz : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (W n)‖ < z.re) :
      IsUnit (W n - z • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    hShiftUnitGen n (by omega) (W n) z hz
  have hRatio (n : ℕ) (hn : max 1 (2 * r) ≤ n) (z : ℂ)
      (hu : IsUnit (W n - z • (1 : Matrix (Fin n) (Fin n) ℂ))) :
      (H n - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
        (W n - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det * Fn n z := by
    by_cases hr : r = 0
    · haveI : IsEmpty (Fin (2 * r)) := ⟨fun j => by have hj := j.isLt; omega⟩
      have hmul : U n * T = 0 := by ext i j; exact isEmptyElim j
      simp [H, Fn, hmul, Matrix.det_isEmpty]
    · have hh := statopia_math_node_718705025_325bbd61 n (2 * r)
        ((le_max_left 1 (2 * r)).trans hn) (by omega)
        (W n - z • (1 : Matrix (Fin n) (Fin n) ℂ)) hu (U n) (T * (U n).conjTranspose)
      have heq : H n - z • (1 : Matrix (Fin n) (Fin n) ℂ) =
          W n - z • (1 : Matrix (Fin n) (Fin n) ℂ) + U n * (T * (U n).conjTranspose) := by
        rw [← Matrix.mul_assoc]
        dsimp only [H]
        abel
      rw [heq, hh]
      simp only [Fn, Matrix.mul_assoc]
  have hChar (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (z : ℂ) :
      ((Matrix.scalar (Fin n)) z - A).det = ∏ i : Fin n, (z - (hA.eigenvalues i : ℂ)) := by
    rw [← Matrix.eval_charpoly, hA.charpoly_eq, Polynomial.eval_prod]
    simp
  have hScalar (n : ℕ) (z : ℂ) : (Matrix.scalar (Fin n)) z = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.scalar_apply, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    change z = z * 1
    exact (mul_one z).symm
  have hDetDiff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (z : ℂ) :
      (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
        (-1 : ℂ) ^ n * ∏ i : Fin n, (z - (hA.eigenvalues i : ℂ)) := by
    rw [← hScalar, ← neg_sub, Matrix.det_neg, hChar n A hA, Fintype.card_fin]
  have hAnalyticDet (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (z : ℂ) :
      AnalyticAt ℂ (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) z := by
    simp only [hDetDiff n A hA]
    apply AnalyticAt.mul analyticAt_const
    have hprod (s : Finset (Fin n)) : AnalyticAt ℂ (fun w : ℂ => ∏ i ∈ s, (w - (hA.eigenvalues i : ℂ))) z := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (analyticAt_const (v := (1 : ℂ)) (x := z))
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (analyticAt_id.sub analyticAt_const).mul ih
    exact hprod Finset.univ
  have hOpen (a : ℝ) : IsOpen {z : ℂ | a < z.re} := by
    exact isOpen_lt continuous_const (by fun_prop)
  have hDetNonzero (n : ℕ) (hn : max 1 (2 * r) ≤ n) (z : ℂ)
      (hz : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (W n)‖ < z.re) :
      (W n - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (hShiftUnit n hn z hz)).ne_zero
  have hFnLocal (n : ℕ) (hn : max 1 (2 * r) ≤ n) {z : ℂ}
      (hz : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (W n)‖ < z.re) :
      Fn n =ᶠ[𝓝 z] (fun w => (H n - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det /
        (W n - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) := by
    filter_upwards [(hOpen _).mem_nhds hz] with w hw
    exact (eq_div_iff (hDetNonzero n hn w hw)).mpr <| by
      rw [mul_comm, ← hRatio n hn w (hShiftUnit n hn w hw)]
  have hFnAnalytic (n : ℕ) (hn : max 1 (2 * r) ≤ n) {z : ℂ}
      (hz : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (W n)‖ < z.re) :
      AnalyticAt ℂ (Fn n) z :=
    ((hAnalyticDet n (H n) (hH n hn) z).div (hAnalyticDet n (W n) (hW n hn) z)
      (hDetNonzero n hn z hz)).congr (hFnLocal n hn hz).symm
  have hOrderLinear (z a : ℂ) : analyticOrderAt (fun w : ℂ => w - a) z = if a = z then 1 else 0 := by
    have ha : AnalyticAt ℂ (fun w : ℂ => w - a) z := analyticAt_id.sub analyticAt_const
    split_ifs with h
    · subst a
      change analyticOrderAt (fun w : ℂ => w - z) z = ((1 : ℕ) : ENat)
      apply ha.analyticOrderAt_eq_natCast.mpr
      exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall (by simp [smul_eq_mul])⟩
    · exact ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hOrderDet (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (z : ℂ) :
      analyticOrderAt (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) z =
        ((Finset.univ.filter (fun i => (hA.eigenvalues i : ℂ) = z)).card : ENat) := by
    let P (s : Finset (Fin n)) (w : ℂ) := ∏ i ∈ s, (w - (hA.eigenvalues i : ℂ))
    have hprod (s : Finset (Fin n)) : AnalyticAt ℂ (P s) z ∧
        analyticOrderAt (P s) z = ((s.filter (fun i => (hA.eigenvalues i : ℂ) = z)).card : ENat) := by
      induction s using Finset.induction_on with
      | empty =>
        have h : AnalyticAt ℂ (P ∅) z := by simpa [P] using (analyticAt_const (v := (1 : ℂ)) (x := z))
        exact ⟨h, by simpa [P] using (h.analyticOrderAt_eq_zero.mpr (by simp [P]))⟩
      | @insert i s hi ih =>
        have he : P (insert i s) = (fun w : ℂ => w - (hA.eigenvalues i : ℂ)) * P s := by
          funext w
          simp [P, Finset.prod_insert hi]
        have hlin : AnalyticAt ℂ (fun w : ℂ => w - (hA.eigenvalues i : ℂ)) z := analyticAt_id.sub analyticAt_const
        rw [he]
        refine ⟨hlin.mul ih.1, ?_⟩
        rw [analyticOrderAt_mul hlin ih.1, ih.2, hOrderLinear, Finset.filter_insert]
        split_ifs with h
        · have hni : i ∉ s.filter (fun i => (hA.eigenvalues i : ℂ) = z) := fun hm => hi (Finset.mem_filter.mp hm).1
          rw [Finset.card_insert_of_notMem hni, ENat.coe_add, add_comm]
          rfl
        · exact zero_add _
    have he : (fun w : ℂ => (A - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det) =
        (fun _ : ℂ => (-1 : ℂ) ^ n) * P Finset.univ := funext (hDetDiff n A hA)
    have hc : AnalyticAt ℂ (fun _ : ℂ => (-1 : ℂ) ^ n) z := analyticAt_const
    rw [he, analyticOrderAt_mul hc (hprod Finset.univ).1,
      hc.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), zero_add, (hprod Finset.univ).2]
  have hOrderFnAux (n : ℕ) (hn : max 1 (2 * r) ≤ n) {z : ℂ}
      (hz : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (W n)‖ < z.re) :
      analyticOrderAt (Fn n) z = ((Finset.univ.filter (fun i => ((hH n hn).eigenvalues i : ℂ) = z)).card : ENat) := by
    let d (w : ℂ) := (W n - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det
    let p (w : ℂ) := (H n - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det
    have he : d * Fn n =ᶠ[𝓝 z] p := by
      filter_upwards [(hOpen _).mem_nhds hz] with w hw
      exact (hRatio n hn w (hShiftUnit n hn w hw)).symm
    have hd := hAnalyticDet n (W n) (hW n hn) z
    have ho := analyticOrderAt_congr he
    rw [analyticOrderAt_mul hd (hFnAnalytic n hn hz), hd.analyticOrderAt_eq_zero.mpr (hDetNonzero n hn z hz), zero_add] at ho
    exact ho.trans (hOrderDet n (H n) (hH n hn) z)
  have hOrderFn (n : ℕ) (hn : max 1 (2 * r) ≤ n) {z : ℂ}
      (hz : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (W n)‖ < z.re) :
      analyticOrderAt (Fn n) z = ((Finset.univ.filter (fun i : Fin n => (eig n i.val : ℂ) = z)).card : ENat) := by
    rw [hOrderFnAux n hn hz]
    congr 1
    let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let e : Fin n ≃ Fin n := e₀.symm.trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
    apply Finset.card_bijective e e.bijective
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hEig n hn]
    have he : Fin.cast (Fintype.card_fin n).symm (e i) = e₀.symm i := by
      apply Fin.ext
      rfl
    rw [he]
    rfl
  have hIsolate (s : ℝ) (hs : s ∈ supercritical) : ∃ R > 0,
      ∀ z ∈ Metric.ball (rho s : ℂ) R, z ≠ (rho s : ℂ) → F z ≠ 0 := by
    have hreal : rho s ∈ Set.Ioi (2 : ℝ) ∩ {x : ℝ | F (x : ℂ) = 0} := by
      rw [hFdata.2.1]
      exact ⟨s, hs, rfl⟩
    obtain ⟨a, ha, hsa⟩ := exists_between (show 2 < rho s from hreal.1)
    have hf := hFdata.1 (rho s : ℂ) (hDomain ha hsa)
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with hh | hh
    · exfalso
      exact ENat.coe_ne_top _ ((hFdata.2.2.1 s hs).symm.trans (analyticOrderAt_eq_top.mpr hh))
    · obtain ⟨R, hR, hSub⟩ := Metric.mem_nhdsWithin_iff.mp hh
      exact ⟨R, hR, fun z hz hne => hSub ⟨hz, hne⟩⟩
  have hDiskCount (s : ℝ) (hs : s ∈ supercritical) (R : ℝ) (hR : 0 < R)
      (hsep : 2 < rho s - R)
      (hIso : ∀ z ∈ Metric.closedBall (rho s : ℂ) R, z ≠ (rho s : ℂ) → F z ≠ 0) :
      ∀ᶠ n in atTop, Set.encard {p : ℂ × ℕ | p.1 ∈ Metric.ball (rho s : ℂ) R ∧
        (p.2 : ENat) < analyticOrderAt (Fn n) p.1} =
      Set.encard {p : ℂ × ℕ | p.1 ∈ Metric.ball (rho s : ℂ) R ∧
        (p.2 : ENat) < analyticOrderAt F p.1} := by
    obtain ⟨a, ha, hsa⟩ := exists_between hsep
    let D : Set ℂ := {z : ℂ | a < z.re}
    have hd : Metric.closedBall (rho s : ℂ) R ⊆ D := by
      intro z hz
      have hh : rho s - z.re ≤ dist z (rho s : ℂ) := by
        rw [dist_comm, dist_eq_norm]
        exact Complex.re_le_norm ((rho s : ℂ) - z)
      change a < z.re
      have hz' : dist z (rho s : ℂ) ≤ R := hz
      linarith
    have hSphere : Metric.sphere (rho s : ℂ) R ⊆ Metric.closedBall (rho s : ℂ) R := by
      intro z hz
      exact le_of_eq (show dist z (rho s : ℂ) = R from hz)
    apply uniform_analytic_disk_zero_count_628d093f _ R hR D (hOpen a) hd F Fn
      (fun z hz => (hFdata.1 z (hDomain ha hz)).differentiableAt.differentiableWithinAt)
    · filter_upwards [eventually_ge_atTop (max 1 (2 * r)), (tendsto_order.mp hNorm).2 a ha] with n hn hb
      intro z hz
      exact (hFnAnalytic n hn (hb.trans hz)).differentiableAt.differentiableWithinAt
    · exact hUniform _ (isCompact_sphere _ _) ((hSphere.trans hd).trans (hDomain ha))
    · intro z hz
      apply hIso z (hSphere hz)
      intro he
      subst z
      have hh : dist (rho s : ℂ) (rho s : ℂ) = R := hz
      exact hR.ne' (by simpa only [dist_self] using hh.symm)
  have hFiberCount {d : ℕ} (v : Fin d → ℂ) (D : Set ℂ) (S : Finset (Fin d)) :
      {p : ℂ × ℕ | p.1 ∈ D ∧ p.2 < (S.filter (fun i => v i = p.1)).card}.encard =
        ((S.filter (fun i => v i ∈ D)).card : ENat) := by
    let C (s : Finset (Fin d)) (z : ℂ) := (s.filter (fun i => v i = z)).card
    let P (s : Finset (Fin d)) : Set (ℂ × ℕ) := {p | p.1 ∈ D ∧ p.2 < C s p.1}
    change (P S).encard = _
    induction S using Finset.induction_on with
    | empty => simp [P, C]
    | @insert i S hi ih =>
      have hc (z : ℂ) : C (insert i S) z = C S z + if v i = z then 1 else 0 := by
        simp only [C, Finset.filter_insert]
        split_ifs
        · exact Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1)
        · simp
      by_cases hv : v i ∈ D
      · let p : ℂ × ℕ := (v i, C S (v i))
        have he : P (insert i S) = insert p (P S) := by
          ext q
          change (q.1 ∈ D ∧ q.2 < C (insert i S) q.1) ↔ q ∈ insert p (P S)
          rw [hc]
          simp only [Set.mem_insert_iff, P, Set.mem_setOf_eq]
          by_cases hq : v i = q.1
          · rw [if_pos hq]
            have hpair : q = p ↔ q.2 = C S q.1 := by
              constructor
              · rintro rfl; rfl
              · intro h; apply Prod.ext hq.symm; simpa only [← hq] using h
            rw [hpair]
            have hmem : q.1 ∈ D := hq ▸ hv
            simp only [hmem, true_and]
            omega
          · have hp : q ≠ p := fun h => hq (congrArg Prod.fst h).symm
            simp [hq, hp]
        have hp : p ∉ P S := fun h => (Nat.lt_irrefl _) h.2
        have hf : i ∉ S.filter (fun i => v i ∈ D) := fun h => hi (Finset.mem_filter.mp h).1
        rw [he, Set.encard_insert_of_notMem hp, ih, Finset.filter_insert, if_pos hv,
          Finset.card_insert_of_notMem hf, ENat.coe_add, ENat.coe_one]
      · have he : P (insert i S) = P S := by
          ext q
          change (q.1 ∈ D ∧ q.2 < C (insert i S) q.1) ↔ (q.1 ∈ D ∧ q.2 < C S q.1)
          rw [hc]
          by_cases hq : v i = q.1
          · have hn : q.1 ∉ D := hq ▸ hv
            simp [hn]
          · simp [hq]
        rw [he, ih, Finset.filter_insert, if_neg hv]
  have hRho (s : ℝ) (hs : s ∈ supercritical) : 2 < rho s := by
    have hh : rho s ∈ Set.Ioi (2 : ℝ) ∩ {x : ℝ | F (x : ℂ) = 0} := by
      rw [hFdata.2.1]
      exact ⟨s, hs, rfl⟩
    exact hh.1
  have hLocalCount (s : ℝ) (hs : s ∈ supercritical) (R : ℝ) (hR : 0 < R)
      (hsep : 2 < rho s - R)
      (hIso : ∀ z ∈ Metric.closedBall (rho s : ℂ) R, z ≠ (rho s : ℂ) → F z ≠ 0) :
      ∀ᶠ n in atTop, (Finset.univ.filter (fun i : Fin n => |eig n i.val - rho s| < R)).card =
        (Finset.univ.filter (fun i => theta i = s)).card := by
    let c : ℂ := rho s
    let S : Finset (Fin r) := Finset.univ.filter (fun i => theta i = s)
    let D := Metric.ball c R
    obtain ⟨a, ha, hsa⟩ := exists_between hsep
    have hDb {z : ℂ} (hz : z ∈ D) : a < z.re := by
      have hh : rho s - z.re ≤ dist z c := by
        rw [dist_comm, dist_eq_norm]
        exact Complex.re_le_norm (c - z)
      have hz' : dist z c < R := hz
      linarith
    have hDF {z : ℂ} (hz : z ∈ D) : z ∈ domain := hDomain ha (hDb hz)
    have hball {z : ℂ} (hz : z ∈ D) : z ∈ Metric.closedBall c R :=
      le_of_lt (show dist z c < R from hz)
    have hlimSet : {p : ℂ × ℕ | p.1 ∈ D ∧ (p.2 : ENat) < analyticOrderAt F p.1} =
        {p : ℂ × ℕ | p.1 ∈ D ∧ p.2 < (S.filter (fun _ => c = p.1)).card} := by
      ext p
      simp only [Set.mem_setOf_eq]
      by_cases hp : p.1 ∈ D
      · simp only [hp, true_and]
        by_cases he : p.1 = c
        · rw [he, hFdata.2.2.1 s hs]
          simp [S, c, ENat.coe_lt_coe]
        · rw [(hFdata.1 _ (hDF hp)).analyticOrderAt_eq_zero.mpr (hIso _ (hball hp) he)]
          simp [Ne.symm he]
      · simp [hp]
    have hlim := hFiberCount (fun _ : Fin r => c) D S
    have hc : c ∈ D := by simpa [D, Metric.mem_ball] using hR
    rw [← hlimSet] at hlim
    have hlim' : {p : ℂ × ℕ | p.1 ∈ D ∧ (p.2 : ENat) < analyticOrderAt F p.1}.encard = (S.card : ENat) := by
      simpa [hc] using hlim
    filter_upwards [hDiskCount s hs R hR hsep hIso, eventually_ge_atTop (max 1 (2 * r)),
      (tendsto_order.mp hNorm).2 a ha] with n hn htail hb
    change {p : ℂ × ℕ | p.1 ∈ D ∧ (p.2 : ENat) < analyticOrderAt (Fn n) p.1}.encard = _ at hn
    rw [hlim'] at hn
    have hfinSet : {p : ℂ × ℕ | p.1 ∈ D ∧ (p.2 : ENat) < analyticOrderAt (Fn n) p.1} =
        {p : ℂ × ℕ | p.1 ∈ D ∧ p.2 < (Finset.univ.filter (fun i : Fin n => (eig n i.val : ℂ) = p.1)).card} := by
      ext p
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hp, hh⟩
        exact ⟨hp, by rwa [hOrderFn n htail (hb.trans (hDb hp)), ENat.coe_lt_coe] at hh⟩
      · rintro ⟨hp, hh⟩
        exact ⟨hp, by rwa [hOrderFn n htail (hb.trans (hDb hp)), ENat.coe_lt_coe]⟩
    rw [hfinSet, hFiberCount] at hn
    have hDdist (x : ℝ) : (x : ℂ) ∈ D ↔ |x - rho s| < R := by
      change dist (x : ℂ) (rho s : ℂ) < R ↔ _
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
    have he : Finset.univ.filter (fun i : Fin n => (eig n i.val : ℂ) ∈ D) =
        Finset.univ.filter (fun i : Fin n => |eig n i.val - rho s| < R) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hDdist]
    rw [he] at hn
    exact_mod_cast hn
  let op (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
    ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d)) A‖
  have hPerturb (n : ℕ) (hn : max 1 (2 * r) ≤ n) : op n (H n) ≤ op n (W n) + op (2 * r) T := by
    letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.instL2OpNormedRing
    letI : NormedRing (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) := Matrix.instL2OpNormedRing
    simp only [op, Matrix.l2_opNorm_toEuclideanCLM]
    by_cases hr : r = 0
    · haveI : IsEmpty (Fin (2 * r)) := ⟨fun j => by have hj := j.isLt; omega⟩
      have hmul : U n * T = 0 := by ext i j; exact isEmptyElim j
      have hh : H n = W n := by simp [H, hmul]
      rw [hh]
      linarith [norm_nonneg T]
    · letI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
      letI : NormedAddCommGroup (Matrix (Fin n) (Fin (2 * r)) ℂ) := Matrix.instL2OpNormedAddCommGroup
      letI : NormedAddCommGroup (Matrix (Fin (2 * r)) (Fin n) ℂ) := Matrix.instL2OpNormedAddCommGroup
      have hOne : ‖(1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)‖ = 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
      have hu := Matrix.l2_opNorm_conjTranspose_mul_self (U n)
      rw [hU n hn, hOne] at hu
      have hu1 : ‖U n‖ = 1 := by nlinarith [norm_nonneg (U n)]
      have hp : ‖U n * T * (U n).conjTranspose‖ ≤ ‖T‖ := by
        calc
          _ ≤ ‖U n * T‖ * ‖(U n).conjTranspose‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖U n‖ * ‖T‖) * ‖(U n).conjTranspose‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, hu1, one_mul, mul_one]
      exact (norm_add_le _ _).trans (add_le_add_right hp _)
  have hEigUpper (n : ℕ) (hn : max 1 (2 * r) ≤ n) (i : Fin n) : eig n i.val ≤ op n (H n) := by
    by_contra! hh
    let z : ℂ := eig n i.val
    let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let j := e₀ (Fin.cast (Fintype.card_fin n).symm i)
    have hj : ((hH n hn).eigenvalues j : ℂ) = z := by
      dsimp only [z]
      rw [hEig n hn i]
      unfold Matrix.IsHermitian.eigenvalues
      change ((hH n hn).eigenvalues₀ (e₀.symm (e₀ _)) : ℂ) = _
      rw [Equiv.symm_apply_apply]
    have hzero : (H n - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
      rw [hDetDiff n (H n) (hH n hn)]
      have hp : (∏ j : Fin n, (z - ((hH n hn).eigenvalues j : ℂ))) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.mpr hj.symm)
      simp [hp]
    have hu := hShiftUnitGen n (by omega) (H n) z hh
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hzero
  have hBound : ∀ᶠ n in atTop, ∀ i : Fin n, eig n i.val ≤ 3 + op (2 * r) T := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * r)), (tendsto_order.mp hNorm).2 3 (by norm_num)] with n hn hb i
    change op n (W n) < 3 at hb
    exact (hEigUpper n hn i).trans ((hPerturb n hn).trans (by linarith))
  have hExclude (a : ℝ) (ha : 2 < a) (K : Set ℝ) (hK : IsCompact K)
      (haK : ∀ x ∈ K, a ≤ x) (hKzero : ∀ x ∈ K, F (x : ℂ) ≠ 0) :
      ∀ᶠ n in atTop, ∀ i : Fin n, eig n i.val ∉ K := by
    let L : Set ℂ := Complex.ofReal '' K
    have hL : IsCompact L := hK.image Complex.continuous_ofReal
    obtain ⟨b, hb, hba⟩ := exists_between ha
    have hLD : L ⊆ domain := by
      rintro z ⟨x, hx, rfl⟩
      exact hDomain hb (show b < x from hba.trans_le (haK x hx))
    by_cases hne : L.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hL.exists_isMinOn hne
        (hFdata.1.differentiableOn.continuousOn.mono hLD |>.norm)
      have hz0 : 0 < ‖F z‖ := by
        obtain ⟨x, hx, rfl⟩ := hz
        exact norm_pos_iff.mpr (hKzero x hx)
      have he := (Metric.tendstoUniformlyOn_iff.mp (hUniform L hL hLD)) _ hz0
      filter_upwards [he, eventually_ge_atTop (max 1 (2 * r)), (tendsto_order.mp hNorm).2 b hb] with n hun hn hnorm i hi
      let x : ℂ := eig n i.val
      have hx : x ∈ L := ⟨eig n i.val, hi, rfl⟩
      have hnx : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (W n)‖ < x.re :=
        hnorm.trans (hba.trans_le (haK _ hi))
      have ho := hOrderFn n hn hnx
      have hpos : 0 < (Finset.univ.filter (fun j : Fin n => (eig n j.val : ℂ) = x)).card := by
        exact Finset.card_pos.mpr ⟨i, by simp [x]⟩
      have hzero : Fn n x = 0 := by
        by_contra hne'
        rw [(hFnAnalytic n hn hnx).analyticOrderAt_eq_zero.mpr hne'] at ho
        exact (ne_of_gt (show (0 : ENat) < ((Finset.univ.filter (fun j : Fin n => (eig n j.val : ℂ) = x)).card : ENat) by exact_mod_cast hpos)) ho.symm
      have hd := hun x hx
      rw [hzero] at hd
      have ham : ‖F z‖ ≤ ‖F x‖ := hmin hx
      exact (not_lt_of_ge ham) (by simpa [dist_eq_norm] using hd)
    · exact Filter.Eventually.of_forall (fun n i hi => hne ⟨(eig n i.val : ℂ), eig n i.val, hi, rfl⟩)
  have hSmall {α : Type} (S : Finset α) (f : α → ℝ) (h : ∀ i ∈ S, 0 < f i) :
      ∃ δ > 0, ∀ i ∈ S, δ < f i := by
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S f hS
      exact ⟨f i / 2, by linarith [h i hi], fun j hj => by linarith [h i hi, hmin j hj]⟩
    · exact ⟨1, one_pos, fun i hi => (hS ⟨i, hi⟩).elim⟩
  have hRhoStrict {s t : ℝ} (hs : s ∈ supercritical) (ht : t ∈ supercritical) (hne : s ≠ t) : rho s ≠ rho t := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hFdata.2.2.2 hs ht h).ne
    · exact (hFdata.2.2.2 ht hs h).ne'
  let S : Finset ℝ := (Finset.univ.filter (fun j : Fin r => 1 < theta j)).image theta
  have hS (s : ℝ) : s ∈ S ↔ s ∈ supercritical := by
    change s ∈ (Finset.univ.filter (fun j : Fin r => 1 < theta j)).image theta ↔ _
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, supercritical, Set.mem_inter_iff,
      Set.mem_range, Set.mem_Ioi]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, hj⟩
    · rintro ⟨⟨j, rfl⟩, hj⟩
      exact ⟨j, hj, rfl⟩
  have hRadii (a : ℝ) (ha : 2 < a) (hfa : F (a : ℂ) ≠ 0) :
      ∃ R > 0, (∀ s ∈ S, R < |rho s - a|) ∧
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 2 * R < |rho s - rho t|) ∧
        (∀ s ∈ S, ∀ z ∈ Metric.closedBall (rho s : ℂ) R, z ≠ (rho s : ℂ) → F z ≠ 0) := by
    have hne (s : ℝ) (hs : s ∈ S) : rho s ≠ a := by
      have hz : rho s ∈ Set.Ioi (2 : ℝ) ∩ {x : ℝ | F (x : ℂ) = 0} := by
        rw [hFdata.2.1]
        exact ⟨s, (hS s).mp hs, rfl⟩
      intro he
      exact hfa (he ▸ hz.2)
    have hIso (s : ℝ) : ∃ R > 0, s ∈ S →
        ∀ z ∈ Metric.ball (rho s : ℂ) R, z ≠ (rho s : ℂ) → F z ≠ 0 := by
      by_cases hs : s ∈ S
      · obtain ⟨R, hR, h⟩ := hIsolate s ((hS s).mp hs)
        exact ⟨R, hR, fun _ => h⟩
      · exact ⟨1, one_pos, fun h => (hs h).elim⟩
    choose w hw hwin using hIso
    obtain ⟨R₁, hR₁, h₁⟩ := hSmall S (fun s => min (w s) |rho s - a|) (fun s hs =>
      lt_min (hw s) (abs_pos.mpr (sub_ne_zero.mpr (hne s hs))))
    let SS := (S ×ˢ S).filter (fun st : ℝ × ℝ => st.1 ≠ st.2)
    obtain ⟨R₂, hR₂, h₂⟩ := hSmall SS (fun st => |rho st.1 - rho st.2| / 2) (by
      intro st hst
      obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hst
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hRhoStrict ((hS _).mp h1) ((hS _).mp h2) hne))) (by norm_num))
    refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_, ?_, ?_⟩
    · intro s hs
      exact (min_le_left _ _).trans_lt ((h₁ s hs).trans_le (min_le_right _ _))
    · intro s hs t ht hne
      have hh := h₂ (s, t) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, hne⟩)
      have hle : min R₁ R₂ ≤ R₂ := min_le_right _ _
      dsimp at hh
      linarith
    · intro s hs z hz hne
      have hlt : min R₁ R₂ < w s := (min_le_left _ _).trans_lt ((h₁ s hs).trans_le (min_le_left _ _))
      exact hwin s hs z (Metric.closedBall_subset_ball hlt hz) hne
  have hThreshold (a : ℝ) (ha : 2 < a) (hfa : F (a : ℂ) ≠ 0) :
      ∀ᶠ n in atTop, (Finset.univ.filter (fun i : Fin n => a < eig n i.val)).card =
        (Finset.univ.filter (fun j : Fin r => 1 < theta j ∧ a < rho (theta j))).card := by
    obtain ⟨R, hR, hSide, hSep, hIso⟩ := hRadii a ha hfa
    let Sₐ := S.filter (fun s => a < rho s)
    let I (s : ℝ) : Set ℝ := Metric.ball (rho s) R
    let B := 3 + op (2 * r) T
    let K := Set.Icc a B \ ⋃ s : {s // s ∈ Sₐ}, I s.val
    have hK : IsCompact K := CompactIccSpace.isCompact_Icc.diff (isOpen_iUnion (fun _ => Metric.isOpen_ball))
    have hKa : ∀ x ∈ K, a ≤ x := fun _ hx => hx.1.1
    have hKf : ∀ x ∈ K, F (x : ℂ) ≠ 0 := by
      intro x hx hf
      have hz : x ∈ Set.Ioi (2 : ℝ) ∩ {x : ℝ | F (x : ℂ) = 0} := ⟨ha.trans_le (hKa x hx), hf⟩
      rw [hFdata.2.1] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      have has : a < rho s := lt_of_le_of_ne (hKa _ hx) (fun h => hfa (by rwa [h]))
      have hs' : s ∈ Sₐ := Finset.mem_filter.mpr ⟨(hS s).mpr hs, has⟩
      exact hx.2 (Set.mem_iUnion.mpr ⟨⟨s, hs'⟩, by simpa [I, Metric.mem_ball] using hR⟩)
    let C (n : ℕ) (s : ℝ) := Finset.univ.filter (fun i : Fin n => |eig n i.val - rho s| < R)
    have hc : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Sₐ,
        (C n s).card = (Finset.univ.filter (fun j : Fin r => theta j = s)).card := by
      apply (Finset.finite_toSet Sₐ).eventually_all.mpr
      intro s hs
      change s ∈ Sₐ at hs
      obtain ⟨hs', has⟩ := Finset.mem_filter.mp hs
      have hr := hSide s hs'
      rw [abs_of_pos (sub_pos.mpr has)] at hr
      exact hLocalCount s ((hS s).mp hs') R hR (by linarith) (hIso s hs')
    filter_upwards [hc, hExclude a ha K hK hKa hKf, hBound] with n hcn hkn hbn
    have hdisj : (Sₐ : Set ℝ).PairwiseDisjoint (C n) := by
      intro s hs t ht hne
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have hp := hSep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
      have h₁ := (Finset.mem_filter.mp hi).2
      have h₂ := (Finset.mem_filter.mp hj).2
      rw [abs_sub_comm (eig n i.val) (rho s)] at h₁
      have hd : |rho s - rho t| ≤ |rho s - eig n i.val| + |eig n i.val - rho t| := by
        convert abs_add_le (rho s - eig n i.val) (eig n i.val - rho t) using 2 <;> ring
      linarith
    have hUnion : Finset.univ.filter (fun i : Fin n => a < eig n i.val) = Sₐ.biUnion (C n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hi
        have hmem : eig n i.val ∈ Set.Icc a B := ⟨hi.le, hbn i⟩
        have hU : eig n i.val ∈ ⋃ s : {s // s ∈ Sₐ}, I s.val := by
          by_contra hh
          exact hkn i ⟨hmem, hh⟩
        obtain ⟨s, h⟩ := Set.mem_iUnion.mp hU
        exact ⟨s.val, s.property, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [I, Metric.mem_ball, Real.dist_eq] using h⟩⟩
      · rintro ⟨s, hs, hi⟩
        obtain ⟨hs', has⟩ := Finset.mem_filter.mp hs
        have hr := hSide s hs'
        rw [abs_of_pos (sub_pos.mpr has)] at hr
        have h := (abs_lt.mp (Finset.mem_filter.mp hi).2).1
        linarith
    have he : Finset.univ.filter (fun j : Fin r => theta j ∈ Sₐ) =
        Finset.univ.filter (fun j : Fin r => 1 < theta j ∧ a < rho (theta j)) := by
      apply Finset.filter_congr
      intro j hj
      simp only [Sₐ, Finset.mem_filter, hS, supercritical, Set.mem_inter_iff, Set.mem_range, Set.mem_Ioi]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨j, rfl⟩, h.1⟩, h.2⟩⟩
    rw [hUnion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcn,
      Finset.sum_card_fiberwise_eq_card_filter, he]
  have hPick (l u : ℝ) (hl : 2 ≤ l) (hlu : l < u) : ∃ a, l < a ∧ a < u ∧ F (a : ℂ) ≠ 0 := by
    obtain ⟨a, ha, hnot⟩ := (Set.Ioo_infinite hlu).exists_notMem_finset (S.image rho)
    refine ⟨a, ha.1, ha.2, ?_⟩
    intro hf
    have h : a ∈ Set.Ioi (2 : ℝ) ∩ {x : ℝ | F (x : ℂ) = 0} := ⟨hl.trans_lt ha.1, hf⟩
    rw [hFdata.2.1] at h
    obtain ⟨s, hs, rfl⟩ := h
    exact hnot (Finset.mem_image.mpr ⟨s, (hS s).mpr hs, rfl⟩)
  have hRank {d : ℕ} (p : Fin d → Prop) [DecidablePred p]
      (hp : ∀ i j, i ≤ j → p j → p i) (j : Fin d) :
      j.val < (Finset.univ.filter p).card ↔ p j := by
    constructor
    · contrapose!
      intro h
      have hsub : Finset.univ.filter p ⊆ Finset.univ.filter (fun i : Fin d => i.val < j.val) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra! hh
        exact h (hp j i hh (Finset.mem_filter.mp hi).2)
      exact (Finset.card_le_card hsub).trans (by rw [Fin.card_filter_val_lt]; omega)
    · intro h
      have hsub : Finset.univ.filter (fun i : Fin d => i.val < j.val + 1) ⊆ Finset.univ.filter p := by
        intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i j (show i.val ≤ j.val by omega) h⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_filter_val_lt, min_eq_right (by omega : j.val + 1 ≤ d)] at hcard
      omega
  have hSuperRank (j : Fin r) : j.val < m ↔ 1 < theta j :=
    hRank _ (fun i j hij hj => hj.trans_le (hOrder hij)) j
  have hTargetRank (a : ℝ) (j : Fin r) :
      j.val < (Finset.univ.filter (fun i : Fin r => 1 < theta i ∧ a < rho (theta i))).card ↔
        1 < theta j ∧ a < rho (theta j) := by
    apply hRank
    intro i j hij hj
    have hh := hOrder hij
    have hi := hj.1.trans_le hh
    refine ⟨hi, hj.2.trans_le ?_⟩
    rcases lt_or_eq_of_le hh with h | h
    · exact (hFdata.2.2.2 ⟨⟨j, rfl⟩, hj.1⟩ ⟨⟨i, rfl⟩, hi⟩ h).le
    · rw [h]
  have hAtThreshold (a : ℝ) (ha : 2 < a) (hfa : F (a : ℂ) ≠ 0) (j : Fin r) :
      ∀ᶠ n in atTop, (a < eig n j.val ↔ 1 < theta j ∧ a < rho (theta j)) := by
    filter_upwards [hThreshold a ha hfa, eventually_ge_atTop (max 1 (2 * r)),
      eventually_ge_atTop (j.val + 1)] with n hc hn hj
    let i : Fin n := ⟨j.val, by omega⟩
    have h := hRank (fun k : Fin n => a < eig n k.val) (fun k l hkl hl => hl.trans_le (hAnti n hn hkl)) i
    rw [hc] at h
    exact h.symm.trans (hTargetRank a j)
  have hOutlier (j : Fin r) (hj : j.val < m) :
      Tendsto (fun n => eig n j.val) atTop (𝓝 (rho (theta j))) := by
    have ht := (hSuperRank j).mp hj
    have hr := hRho (theta j) ⟨⟨j, rfl⟩, ht⟩
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨a, hla, hau, hfa⟩ := hPick (max 2 b) (rho (theta j)) (le_max_left _ _) (max_lt hr hb)
      have ha := (le_max_left (2 : ℝ) b).trans_lt hla
      filter_upwards [hAtThreshold a ha hfa j] with n hn
      exact ((le_max_right (2 : ℝ) b).trans_lt hla).trans (hn.mpr ⟨ht, hau⟩)
    · intro b hb
      obtain ⟨a, hla, hau, hfa⟩ := hPick (rho (theta j)) b hr.le hb
      filter_upwards [hAtThreshold a (hr.trans hla) hfa j] with n hn
      exact (not_lt.mp (fun hh => (not_lt_of_ge hla.le) (hn.mp hh).2)).trans_lt hau
  have hEdgeUpper (k : ℕ) (b : ℝ) (hb : 2 < b) : ∀ᶠ n in atTop, eig n (m + k) < b := by
    obtain ⟨a, ha, hab, hfa⟩ := hPick 2 b le_rfl hb
    filter_upwards [hThreshold a ha hfa, eventually_ge_atTop (max 1 (2 * r)),
      eventually_ge_atTop (m + k + 1)] with n hc hn hnk
    let j : Fin n := ⟨m + k, by omega⟩
    have h := hRank (fun i : Fin n => a < eig n i.val) (fun i j hij hj => hj.trans_le (hAnti n hn hij)) j
    have hle : (Finset.univ.filter (fun i : Fin r => 1 < theta i ∧ a < rho (theta i))).card ≤ m := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    have hnot : ¬ a < eig n (m + k) := by
      intro hh
      have ht := h.mpr hh
      rw [hc] at ht
      change m + k < _ at ht
      omega
    exact (not_lt.mp hnot).trans_lt hab
  have hEmpCount (n : ℕ) (G : Set ℝ) (hG : MeasurableSet G) :
      empirical n G = (n : ℝ≥0∞)⁻¹ * ((Finset.univ.filter (fun i : Fin n => eig n i.val ∈ G)).card : ℝ≥0∞) := by
    dsimp only [empirical]
    rw [Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul]
    congr 1
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [Measure.dirac_apply' _ hG]
    by_cases h : eig n i.val ∈ G <;> simp [Set.indicator, h]
  have hEmpProb (n : ℕ) (hn : 0 < n) : IsProbabilityMeasure (empirical n) := by
    constructor
    rw [hEmpCount n Set.univ MeasurableSet.univ]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)
  let P (n : ℕ) : ProbabilityMeasure ℝ :=
    if hn : 0 < n then ⟨empirical n, hEmpProb n hn⟩ else
      ⟨muSC, Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure⟩
  let Psc : ProbabilityMeasure ℝ := ⟨muSC, Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure⟩
  have hP (n : ℕ) (hn : 0 < n) : (P n : Measure ℝ) = empirical n := by
    dsimp only [P]
    rw [dif_pos hn]
    rfl
  have hPTendsto : Tendsto P atTop (𝓝 Psc) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    apply (hWeak f).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hP n (by omega)]
  have hSCpos (b : ℝ) (hb : b < 2) : 0 < muSC (Set.Ioi b) := by
    let d := Statlib.RandomMatrix.Vocabulary.semicircleDensity
    change 0 < (volume.withDensity (fun t => ENNReal.ofReal (d t))) (Set.Ioi b)
    rw [withDensity_apply _ measurableSet_Ioi]
    have hd : Measurable (fun t => ENNReal.ofReal (d t)) := by
      dsimp only [d, Statlib.RandomMatrix.Vocabulary.semicircleDensity]
      apply ENNReal.measurable_ofReal.comp
      exact Measurable.ite (p := fun x : ℝ => -2 ≤ x ∧ x ≤ 2) measurableSet_Icc (by fun_prop) (by fun_prop)
    apply (setLIntegral_pos_iff hd).mpr
    have hsub : Set.Ioo (max b (-2)) 2 ⊆ Function.support (fun t => ENNReal.ofReal (d t)) ∩ Set.Ioi b := by
      intro x hx
      have hleft : -2 < x := (le_max_right b (-2 : ℝ)).trans_lt hx.1
      have hright : x < 2 := hx.2
      refine ⟨?_, (le_max_left b (-2 : ℝ)).trans_lt hx.1⟩
      change ENNReal.ofReal (d x) ≠ 0
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      have hrad : 0 < 4 - x ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hright) (by linarith : 0 < 2 + x)]
      dsimp only [d, Statlib.RandomMatrix.Vocabulary.semicircleDensity]
      rw [if_pos ⟨hleft.le, hright.le⟩]
      exact div_pos (Real.sqrt_pos.mpr hrad) (by positivity)
    exact (show 0 < volume (Set.Ioo (max b (-2)) 2) by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr (max_lt hb (by norm_num))).trans_le (measure_mono hsub)
  have hEdgeLower (j : ℕ) (b : ℝ) (hb : b < 2) : ∀ᶠ n in atTop, b < eig n j := by
    let G := Set.Ioi b
    have hG : IsOpen G := isOpen_Ioi
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hPTendsto hG
    have hp : 0 < (Psc : Measure ℝ) G := hSCpos b hb
    obtain ⟨c, hc, hcp⟩ := exists_between hp
    have hm : ∀ᶠ n in atTop, c < (P n : Measure ℝ) G :=
      eventually_lt_of_lt_liminf (hcp.trans_le hlim)
    have ht : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * (j : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
        (b := (j : ℝ≥0∞)) (Or.inr (by simp))
    filter_upwards [hm, (tendsto_order.mp ht).2 c hc, eventually_ge_atTop (j + 1),
      eventually_ge_atTop (max 1 (2 * r))] with n hmass hsmall hj hn
    rw [hP n (by omega), hEmpCount n G hG.measurableSet] at hmass
    let i : Fin n := ⟨j, by omega⟩
    apply (hRank (fun k : Fin n => eig n k.val ∈ G)
      (fun k l hkl hl => (show b < eig n l.val from hl).trans_le (hAnti n hn hkl)) i).mp
    by_contra! hle
    change (Finset.univ.filter (fun k : Fin n => eig n k.val ∈ G)).card ≤ j at hle
    have hle' : ((Finset.univ.filter (fun k : Fin n => eig n k.val ∈ G)).card : ℝ≥0∞) ≤ j := by exact_mod_cast hle
    exact (not_lt_of_ge (mul_le_mul_left' hle' _)) (hsmall.trans hmass)
  exact ⟨hOutlier, fun k => tendsto_order.mpr ⟨hEdgeLower (m + k), hEdgeUpper k⟩⟩
  /- @proof-region region.target-node.session.a9bfccad5f378e41 end -/

end Statlib.Imported

