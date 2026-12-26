import Statlib.StatFoundation.BasicAnalysis.ExponentialBounds
import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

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
theorem entropy_resolvent_curvature_bounds_f92833a2 : ∀ (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (R : Matrix (Fin m) (Fin r) ℝ)
    (ell tau lam : ℝ) (hell : 0 < ell) (htau : 0 < tau) (hlam : |lam| ≤ ell / 1024)
    (p : (Fin m → ℝ) → Fin m → ℝ)
    (H K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hp : ∀ (y : Fin m → ℝ) (j : Fin m), 0 < p y j)
    (hH : ∀ y : Fin m → ℝ, (H y).IsSymm)
    (hK : ∀ y : Fin m → ℝ, (K y).IsSymm),
    let Omega := R * R.transpose
    let P := fun y : Fin m → ℝ => Matrix.diagonal (p y)
    let D := fun y : Fin m → ℝ => P y + tau • (1 : Matrix (Fin m) (Fin m) ℝ)
    let Ip := fun y : Fin m → ℝ => H y * (P y)⁻¹ * H y
    let A := fun y : Fin m → ℝ => 1 - lam • ((D y)⁻¹ * H y)
    let J := fun y : Fin m → ℝ => (A y)⁻¹
    let bil := fun (M : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) =>
      dotProduct u (M.mulVec v)
    let quad := fun (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) => bil M v v
    let B := fun y : Fin m → ℝ => Matrix.trace (Omega * H y * (D y)⁻¹ * H y)
    (∀ y : Fin m → ℝ, IsUnit (A y)) →
    (∀ (y : Fin m → ℝ) (j : Fin m),
      (∑ k : Fin m, |((P y)⁻¹ * H y) j k|) ≤ 3 / ell) →
    (∀ (y v : Fin m → ℝ),
      0 ≤ quad (Ip y) v ∧ quad (Ip y) v ≤ quad (K y) v ∧
        quad (K y) v ≤ (12 / ell ^ (2 : ℕ)) * quad (P y) v) →
    (∀ (y z : Fin m → ℝ) (j : Fin m),
      Real.exp (-3 * ‖z - y‖ / ell) ≤ p z j / p y j ∧
        p z j / p y j ≤ Real.exp (3 * ‖z - y‖ / ell)) →
    (∀ y z : Fin m → ℝ, ‖z - y‖ ≤ ell / 10000 →
      (∀ v : Fin m → ℝ, quad (K z) v ≤ 2 * quad (K y) v) ∧
      (∀ w w' : Fin m → ℝ,
        |bil (H z - H y) w w'| ≤ ‖z - y‖ * (quad (K y) w + quad (K y) w'))) →
    (∀ y : Fin m → ℝ,
      let T := Matrix.trace (Omega * H y * (D y - lam • H y)⁻¹ * H y)
      B y / 2 ≤ T ∧ T ≤ 2 * B y) ∧
    (∀ y v : Fin m → ℝ, quad (K y) ((J y - 1).mulVec v) ≤ quad (K y) v / 16384) ∧
    (∀ y z : Fin m → ℝ, ‖z - y‖ ≤ ell / 10000 → ∀ v : Fin m → ℝ,
      |quad (H z * J z - H y * J y) v| ≤ 24 * ‖z - y‖ * quad (K y) v) := by
  /- @proof-region region.target-node.session.a0db251623bb4bec begin -/
  classical
  intro m r hm hr R ell tau lam hell htau hlam p H K hp hH hK
  intro Omega P D Ip A J bil quad B hA hrow hcurv hratio hnear
  have hD (y : Fin m → ℝ) : D y = Matrix.diagonal (fun j => p y j + tau) := by
    dsimp [D, P]
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1
    funext j
    change p y j + tau * 1 = p y j + tau
    rw [mul_one]
  have hPv (y v : Fin m → ℝ) (j : Fin m) : (P y).mulVec v j = p y j * v j :=
    Matrix.mulVec_diagonal _ _ _
  have hdiagUnit (c : Fin m → ℝ) (hc : ∀ j, c j ≠ 0) : IsUnit (Matrix.diagonal c) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ => hc j
  have hInv (c v : Fin m → ℝ) (hc : ∀ j, c j ≠ 0) (j : Fin m) :
      ((Matrix.diagonal c)⁻¹).mulVec v j = (c j)⁻¹ * v j := by
    have hu := Matrix.mul_nonsing_inv (Matrix.diagonal c)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hdiagUnit c hc))
    have hv : (Matrix.diagonal c * (Matrix.diagonal c)⁻¹).mulVec v = v := by
      rw [hu, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hv
    have hj : _ = v j := congrFun hv j
    rw [Matrix.mulVec_diagonal] at hj
    calc
      _ = (c j)⁻¹ * (c j * ((Matrix.diagonal c)⁻¹).mulVec v j) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hc j), one_mul]
      _ = _ := by rw [hj]
  have hDv (y v : Fin m → ℝ) (j : Fin m) :
      ((D y)⁻¹).mulVec v j = (p y j + tau)⁻¹ * v j := by
    rw [hD, hInv _ _ (fun j => (add_pos (hp y j) htau).ne')]
  have hsym (M : Matrix (Fin m) (Fin m) ℝ) (hs : M.IsSymm) (u v : Fin m → ℝ) :
      bil M u v = dotProduct (M.mulVec u) v := by
    change dotProduct u (M.mulVec v) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq]
  have hPq (y v : Fin m → ℝ) : quad (P y) v = ∑ j, p y j * (v j)^2 := by
    change (∑ j, v j * (P y).mulVec v j) = _
    apply Finset.sum_congr rfl
    intro j _
    rw [hPv]
    ring
  have hIq (y v : Fin m → ℝ) :
      quad (Ip y) v = ∑ j, ((H y).mulVec v j)^2 / p y j := by
    change bil (H y * (P y)⁻¹ * H y) v v = _
    rw [mul_assoc]
    change dotProduct v ((H y * ((P y)⁻¹ * H y)).mulVec v) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change bil (H y) v (((P y)⁻¹).mulVec ((H y).mulVec v)) = _
    rw [hsym _ (hH y)]
    apply Finset.sum_congr rfl
    intro j _
    change (H y).mulVec v j * ((Matrix.diagonal (p y))⁻¹).mulVec ((H y).mulVec v) j = _
    rw [hInv _ _ (fun j => (hp y j).ne'), div_eq_mul_inv]
    ring
  have hinvEq (y v : Fin m → ℝ) :
      (J y).mulVec v - lam • ((D y)⁻¹).mulVec ((H y).mulVec ((J y).mulVec v)) = v := by
    have hh : A y * J y = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA y))
    have hh' : (A y * J y).mulVec v = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec v :=
      congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M.mulVec v) hh
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hh'
    change (1 - lam • ((D y)⁻¹ * H y)).mulVec ((J y).mulVec v) = v at hh'
    simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] using hh'
  have hE (y v : Fin m → ℝ) :
      ((J y - 1).mulVec v) = lam • ((D y)⁻¹).mulVec ((H y).mulVec ((J y).mulVec v)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    conv_lhs => arg 2; rw [← hinvEq y v]
    abel
  have hKpos (y v : Fin m → ℝ) : 0 ≤ quad (K y) v :=
    (hcurv y v).1.trans (hcurv y v).2.1
  have hquadAdd (y u v : Fin m → ℝ) :
      quad (K y) (u + v) ≤ 2 * quad (K y) u + 2 * quad (K y) v := by
    have h := hKpos y (u - v)
    dsimp only [quad, bil] at h ⊢
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    linarith
  have hcoef : (12 / ell ^ 2) * lam ^ 2 ≤ (12 / 1024 ^ 2 : ℝ) := by
    have hls := (abs_le.mp hlam)
    have hs : lam ^ 2 ≤ (ell / 1024) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hls.2) (sub_nonneg.mpr hls.1)]
    calc
      _ ≤ (12 / ell ^ 2) * (ell / 1024) ^ 2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp
  have hErr (y z v : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (hpcomp : ∀ j, p y j ≤ c * p z j) :
      quad (K y) ((J z - 1).mulVec v) ≤ (12 / 1024 ^ 2) * c * quad (Ip z) ((J z).mulVec v) := by
    let w := (J z).mulVec v
    let u := (H z).mulVec w
    let e := ((J z - 1).mulVec v)
    have he (j : Fin m) : e j = lam * ((p z j + tau)⁻¹ * u j) := by
      dsimp only [e]
      rw [hE]
      change lam * (((D z)⁻¹).mulVec u j) = _
      rw [hDv]
    have hsum : quad (P y) e ≤ (lam ^ 2 * c) * quad (Ip z) w := by
      rw [hPq, hIq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hd := add_pos (hp z j) htau
      have hpc : p z j / (p z j + tau) ≤ 1 := by
        apply (div_le_iff₀ hd).2
        linarith
      have hpc0 : 0 ≤ p z j / (p z j + tau) := div_nonneg (hp z j).le hd.le
      have hsq : (p z j / (p z j + tau)) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpc) (show 0 ≤ 1 + p z j / (p z j + tau) by linarith)]
      change p y j * (e j)^2 ≤ (lam ^ 2 * c) * ((u j)^2 / p z j)
      rw [he]
      calc
        _ ≤ (c * p z j) * (lam * ((p z j + tau)⁻¹ * u j))^2 :=
          mul_le_mul_of_nonneg_right (hpcomp j) (sq_nonneg _)
        _ = ((lam ^ 2 * c) * ((u j)^2 / p z j)) * (p z j / (p z j + tau)) ^ 2 := by
          field_simp [(hp z j).ne', hd.ne']
          <;> ring
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (sq_nonneg _) hc)
          (div_nonneg (sq_nonneg _) (hp z j).le)) hsq
    calc
      _ ≤ (12 / ell ^ 2) * quad (P y) e := (hcurv y e).2.2
      _ ≤ (12 / ell ^ 2) * ((lam ^ 2 * c) * quad (Ip z) w) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((12 / ell ^ 2) * lam ^ 2) * (c * quad (Ip z) w) := by ring
      _ ≤ (12 / 1024 ^ 2) * (c * quad (Ip z) w) :=
        mul_le_mul_of_nonneg_right hcoef (mul_nonneg hc (hcurv z w).1)
      _ = _ := by ring
  have hW (y v : Fin m → ℝ) : quad (K y) ((J y).mulVec v) ≤ 3 * quad (K y) v := by
    have he := hErr y y v 1 zero_le_one (fun j => by rw [one_mul])
    have hI := (hcurv y ((J y).mulVec v)).2.1
    have h0 := hKpos y v
    have h1 := hKpos y ((J y).mulVec v)
    have h := hquadAdd y v ((J y - 1).mulVec v)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
    have hv : v + ((J y).mulVec v - v) = (J y).mulVec v := by abel
    rw [hv] at h
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at he
    norm_num at he
    linarith
  have hsecond (y v : Fin m → ℝ) : quad (K y) ((J y - 1).mulVec v) ≤ quad (K y) v / 16384 := by
    have he := hErr y y v 1 zero_le_one (fun j => by rw [one_mul])
    have hI := (hcurv y ((J y).mulVec v)).2.1
    have h0 := hKpos y v
    have hw := hW y v
    norm_num at he
    linarith
  refine ⟨?_, hsecond, ?_⟩
  · intro y
    let M := D y - lam • H y
    have hdu : IsUnit (D y) := by
      rw [hD]
      exact hdiagUnit _ (fun j => (add_pos (hp y j) htau).ne')
    have hds : (D y).IsSymm := by
      rw [hD]
      exact Matrix.isSymm_diagonal _
    have hmu : IsUnit M := by
      have he : D y * (D y)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hdu)
      have hfact : D y * A y = M := by
        change D y * (1 - lam • ((D y)⁻¹ * H y)) = D y - lam • H y
        rw [Matrix.mul_sub, mul_one, Matrix.mul_smul, ← mul_assoc, he, one_mul]
      rw [← hfact]
      exact hdu.mul (hA y)
    have hms : M.IsSymm := by
      change (D y - lam • H y).transpose = D y - lam • H y
      rw [Matrix.transpose_sub, Matrix.transpose_smul, hds.eq, (hH y).eq]
    have hnonneg (v : Fin m → ℝ) : 0 ≤ quad (P y) v := by
      rw [hPq]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hp y j).le (sq_nonneg _)
    have hPD (v : Fin m → ℝ) : quad (P y) v ≤ quad (D y) v := by
      rw [hPq, hD]
      change (∑ j, p y j * (v j)^2) ≤ ∑ j, v j * (Matrix.diagonal (fun j => p y j + tau)).mulVec v j
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mulVec_diagonal]
      nlinarith [mul_nonneg htau.le (sq_nonneg (v j))]
    have hlittle (v : Fin m → ℝ) : lam ^ 2 * quad (Ip y) v ≤ (12 / 1024 ^ 2) * quad (P y) v := by
      calc
        _ ≤ lam ^ 2 * ((12 / ell ^ 2) * quad (P y) v) :=
          mul_le_mul_of_nonneg_left ((hcurv y v).2.1.trans (hcurv y v).2.2) (sq_nonneg _)
        _ = ((12 / ell ^ 2) * lam ^ 2) * quad (P y) v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (hnonneg v)
    have hyoung (v : Fin m → ℝ) (s : ℝ) :
        0 ≤ quad (P y) v + 2 * s * quad (H y) v + s ^ 2 * quad (Ip y) v := by
      rw [hPq, hIq]
      change 0 ≤ (∑ j, p y j * (v j)^2) + 2 * s * (∑ j, v j * (H y).mulVec v j) +
        s ^ 2 * ∑ j, ((H y).mulVec v j)^2 / p y j
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_nonneg
      intro j _
      calc
        0 ≤ (p y j * v j + s * (H y).mulVec v j)^2 / p y j :=
          div_nonneg (sq_nonneg _) (hp y j).le
        _ = _ := by field_simp [(hp y j).ne'] <;> ring
    have hforms (v : Fin m → ℝ) : quad (D y) v ≤ 2 * quad M v ∧ quad M v ≤ 2 * quad (D y) v := by
      have hl := hlittle v
      have h1 := hyoung v (4 * lam)
      have h2 := hyoung v (-4 * lam)
      have hq : quad M v = quad (D y) v - lam * quad (H y) v := by
        change dotProduct v ((D y - lam • H y).mulVec v) = _
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul]
        rfl
      rw [hq]
      constructor <;> nlinarith [hPD v, hnonneg v]
    have hvar (N : Matrix (Fin m) (Fin m) ℝ) (hs : N.IsSymm) (hu : IsUnit N) (b x : Fin m → ℝ) :
        quad N (x - N⁻¹.mulVec b) = quad N x - 2 * dotProduct b x + quad N⁻¹ b := by
      let w := N⁻¹.mulVec b
      have hw : N.mulVec w = b := by
        have he := Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det _).mp hu)
        change N.mulVec (N⁻¹.mulVec b) = b
        rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec]
      have hx : dotProduct w (N.mulVec x) = dotProduct b x := by
        change bil N w x = _
        rw [hsym _ hs, hw]
      change dotProduct (x - w) (N.mulVec (x - w)) =
        dotProduct x (N.mulVec x) - 2 * dotProduct b x + dotProduct b w
      rw [Matrix.mulVec_sub, hw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hx,
        dotProduct_comm x b, dotProduct_comm w b]
      ring
    have hinvComp (N L : Matrix (Fin m) (Fin m) ℝ) (hsN : N.IsSymm) (hsL : L.IsSymm)
        (huN : IsUnit N) (huL : IsUnit L) (hn : ∀ x, 0 ≤ quad N x)
        (hNL : ∀ x, quad N x ≤ 2 * quad L x) (b : Fin m → ℝ) :
        quad L⁻¹ b ≤ 2 * quad N⁻¹ b := by
      let w := L⁻¹.mulVec b
      have hL := hvar L hsL huL b w
      have hzero : quad L (w - L⁻¹.mulVec b) = 0 := by
        change quad L (w - w) = 0
        rw [sub_self]
        simp [quad, bil, dotProduct]
      rw [hzero] at hL
      have hN := hvar N hsN huN b ((1 / 2 : ℝ) • w)
      have hN0 := hn ((1 / 2 : ℝ) • w - N⁻¹.mulVec b)
      rw [hN] at hN0
      have hscale : quad N ((1 / 2 : ℝ) • w) = (1 / 4) * quad N w := by
        change dotProduct ((1 / 2 : ℝ) • w) (N.mulVec ((1 / 2 : ℝ) • w)) = _
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
        change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * quad N w) = _
        ring
      rw [hscale, dotProduct_smul] at hN0
      change 0 ≤ (1 / 4) * quad N w - 2 * ((1 / 2) * dotProduct b w) + quad N⁻¹ b at hN0
      linarith [hNL w]
    have hdnon (v : Fin m → ℝ) : 0 ≤ quad (D y) v := (hnonneg v).trans (hPD v)
    have hmnon (v : Fin m → ℝ) : 0 ≤ quad M v := by
      linarith [hdnon v, (hforms v).1]
    let C := H y * R
    have htrace (N : Matrix (Fin m) (Fin m) ℝ) :
        Matrix.trace (Omega * H y * N * H y) = ∑ j : Fin r, quad N (fun i => C i j) := by
      have hct : C.transpose = R.transpose * H y := by
        change (H y * R).transpose = _
        rw [Matrix.transpose_mul, (hH y).eq]
      calc
        _ = Matrix.trace (R * (R.transpose * H y * N * H y)) := by
          simp only [Omega, Matrix.mul_assoc]
        _ = Matrix.trace ((R.transpose * H y * N * H y) * R) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (C.transpose * (N * C)) := by
          rw [hct]
          simp only [C, Matrix.mul_assoc]
        _ = _ := by
          change (∑ j : Fin r, (C.transpose * (N * C)) j j) = _
          apply Finset.sum_congr rfl
          intro j _
          rw [Matrix.mul_apply]
          change (∑ i, C i j * (N * C) i j) = ∑ i, C i j * N.mulVec (fun k => C k j) i
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.mul_apply]
          rfl
    change Matrix.trace (Omega * H y * (D y)⁻¹ * H y) / 2 ≤ Matrix.trace (Omega * H y * M⁻¹ * H y) ∧
      Matrix.trace (Omega * H y * M⁻¹ * H y) ≤ 2 * Matrix.trace (Omega * H y * (D y)⁻¹ * H y)
    rw [htrace, htrace]
    constructor
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      have h := hinvComp M (D y) hms hds hmu hdu hmnon (fun x => (hforms x).2) (fun i => C i j)
      linarith
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        hinvComp (D y) M hds hms hdu hmu hdnon (fun x => (hforms x).1) (fun i => C i j)
  · intro y z hyz v
    let d := ‖z - y‖
    let a := 3 * d / ell
    have hd : 0 ≤ d := norm_nonneg _
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have ha' : a ≤ 1 / 2 := by
      dsimp [a]
      apply (div_le_iff₀ hell).2
      change d ≤ ell / 10000 at hyz
      linarith
    have hexp : Real.exp a ≤ 1 + 2 * a := by
      have he := Statlib.StatFoundation.BasicAnalysis.ExponentialBounds.exp_le_inv_one_sub a (by linarith)
      refine he.trans ?_
      rw [← one_div]
      apply (div_le_iff₀ (show 0 < 1 - a by linarith)).2
      nlinarith [mul_nonneg ha (show 0 ≤ 1 - 2 * a by linarith)]
    have hrat1 (j : Fin m) : p z j ≤ (1 + 2 * a) * p y j :=
      (div_le_iff₀ (hp y j)).mp ((hratio y z j).2.trans hexp)
    have hrat2 (j : Fin m) : p y j ≤ (1 + 2 * a) * p z j := by
      apply (div_le_iff₀ (hp z j)).mp
      have h := (hratio z y j).2
      rw [norm_sub_rev y z] at h
      exact h.trans hexp
    have hpcomp (j : Fin m) : p y j ≤ 2 * p z j :=
      (hrat2 j).trans (mul_le_mul_of_nonneg_right (by linarith) (hp z j).le)
    let w := (J y).mulVec v
    let w' := (J z).mulVec v
    let u := (H y).mulVec w
    let u' := (H z).mulVec w'
    have hw : quad (K y) w ≤ 3 * quad (K y) v := hW y v
    have hw'z : quad (K z) w' ≤ 6 * quad (K y) v := by
      have h1 := hW z v
      have h2 := (hnear y z hyz).1 v
      change quad (K z) w' ≤ _ at h1
      linarith
    have hw' : quad (K y) w' ≤ 3 * quad (K y) v := by
      have he := hErr y z v 2 (by norm_num) hpcomp
      have hi := (hcurv z w').2.1
      have hh := hquadAdd y v ((J z - 1).mulVec v)
      have hv : v + (J z - 1).mulVec v = w' := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        change v + (w' - v) = w'
        abel
      rw [hv] at hh
      change quad (K y) ((J z - 1).mulVec v) ≤ (12 / 1024 ^ 2) * 2 * quad (Ip z) w' at he
      have hn := hKpos y v
      norm_num at he
      linarith
    have hmix : |bil (H z - H y) w w'| ≤ 6 * d * quad (K y) v := by
      refine ((hnear y z hyz).2 w w').trans ?_
      change d * (quad (K y) w + quad (K y) w') ≤ _
      calc
        _ ≤ d * (6 * quad (K y) v) := mul_le_mul_of_nonneg_left (by linarith) hd
        _ = _ := by ring
    have hclose (j : Fin m) :
        |(p z j + tau)⁻¹ - (p y j + tau)⁻¹| ≤ 2 * a / p y j ∧
        |(p z j + tau)⁻¹ - (p y j + tau)⁻¹| ≤ 2 * a / p z j := by
      have hy := hp y j
      have hz := hp z j
      have hdy := add_pos hy htau
      have hdz := add_pos hz htau
      have hb1 : p y j - p z j ≤ 2 * a * p z j := by linarith [hrat2 j]
      have hb2 : p z j - p y j ≤ 2 * a * p y j := by linarith [hrat1 j]
      have hab : |p y j - p z j| ≤ 2 * a * p y j ∧ |p y j - p z j| ≤ 2 * a * p z j := by
        rcases le_total (p z j) (p y j) with hh | hh
        · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
          exact ⟨hb1.trans (mul_le_mul_of_nonneg_left hh (by positivity)), hb1⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr hh), neg_sub]
          exact ⟨hb2, hb2.trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩
      have hprod : 2 * a * (p y j * p z j) ≤ 2 * a * ((p y j + tau) * (p z j + tau)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (by linarith) (by linarith) hz.le hdy.le
      have hrec : (p z j + tau)⁻¹ - (p y j + tau)⁻¹ =
          (p y j - p z j) / ((p y j + tau) * (p z j + tau)) := by
        field_simp [hdy.ne', hdz.ne'] <;> ring
      rw [hrec, abs_div, abs_of_pos (mul_pos hdy hdz)]
      constructor
      · apply (le_div_iff₀ hy).2
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (mul_pos hdy hdz)).2
        calc
          _ ≤ (2 * a * p z j) * p y j := mul_le_mul_of_nonneg_right hab.2 hy.le
          _ = 2 * a * (p y j * p z j) := by ring
          _ ≤ _ := hprod
      · apply (le_div_iff₀ hz).2
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (mul_pos hdy hdz)).2
        calc
          _ ≤ (2 * a * p y j) * p z j := mul_le_mul_of_nonneg_right hab.1 hz.le
          _ = 2 * a * (p y j * p z j) := by ring
          _ ≤ _ := hprod
    let c : Fin m → ℝ := fun j => (p z j + tau)⁻¹ - (p y j + tau)⁻¹
    have hsum : |∑ j, c j * u j * u' j| ≤ a * (quad (Ip y) w + quad (Ip z) w') := by
      rw [hIq, hIq, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      have hcy : |c j| ≤ 2 * a / p y j := (hclose j).1
      have hcz : |c j| ≤ 2 * a / p z j := (hclose j).2
      have hu : 2 * (|u j| * |u' j|) ≤ (u j)^2 + (u' j)^2 := by
        nlinarith [sq_nonneg (|u j| - |u' j|), sq_abs (u j), sq_abs (u' j)]
      change |c j * u j * u' j| ≤ a * ((u j)^2 / p y j + (u' j)^2 / p z j)
      rw [abs_mul, abs_mul, mul_assoc]
      have he := mul_le_mul_of_nonneg_left hu (abs_nonneg (c j))
      have he1 := mul_le_mul_of_nonneg_right hcy (sq_nonneg (u j))
      have he2 := mul_le_mul_of_nonneg_right hcz (sq_nonneg (u' j))
      rw [mul_add, ← mul_assoc, ← mul_assoc] at he
      simp only [div_eq_mul_inv] at he1 he2 ⊢
      linarith
    have hleft : v = w - lam • ((D y)⁻¹).mulVec u := (hinvEq y v).symm
    have hright : v = w' - lam • ((D z)⁻¹).mulVec u' := (hinvEq z v).symm
    have hid : quad (H z * J z - H y * J y) v =
        bil (H z - H y) w w' + lam * (∑ j, c j * u j * u' j) := by
      change dotProduct v ((H z * J z - H y * J y).mulVec v) = _
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change dotProduct v u' - bil (H y) v w = _
      have hb : bil (H y) v w = dotProduct u v := by
        change dotProduct v u = dotProduct u v
        exact dotProduct_comm _ _
      rw [hb]
      conv_lhs => arg 1; arg 1; rw [hleft]
      conv_lhs => arg 2; arg 2; rw [hright]
      have hc : dotProduct u (((D z)⁻¹).mulVec u') - dotProduct (((D y)⁻¹).mulVec u) u' =
          ∑ j, c j * u j * u' j := by
        change (∑ j, u j * ((D z)⁻¹).mulVec u' j) - (∑ j, ((D y)⁻¹).mulVec u j * u' j) = _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hDv, hDv]
        dsimp only [c]
        ring
      have hm' : bil (H z - H y) w w' = dotProduct w u' - dotProduct u w' := by
        change dotProduct w ((H z - H y).mulVec w') = _
        rw [Matrix.sub_mulVec, dotProduct_sub]
        change dotProduct w u' - bil (H y) w w' = _
        rw [hsym _ (hH y)]
      rw [hm', ← hc, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul]
      change dotProduct w u' - lam * dotProduct (((D y)⁻¹).mulVec u) u' -
        (dotProduct u w' - lam * dotProduct u (((D z)⁻¹).mulVec u')) = _
      ring
    have hcorr : |lam * (∑ j, c j * u j * u' j)| ≤ d * quad (K y) v := by
      have hi1 := (hcurv y w).2.1
      have hi2 := (hcurv z w').2.1
      have hn := hKpos y v
      have hlam' : |lam| * a ≤ (3 / 1024) * d := by
        calc
          _ ≤ (ell / 1024) * a := mul_le_mul_of_nonneg_right hlam ha
          _ = _ := by dsimp [a]; field_simp <;> ring
      rw [abs_mul]
      calc
        _ ≤ |lam| * (a * (quad (Ip y) w + quad (Ip z) w')) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ ≤ (|lam| * a) * (9 * quad (K y) v) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ha) (abs_nonneg _)
        _ ≤ ((3 / 1024) * d) * (9 * quad (K y) v) :=
          mul_le_mul_of_nonneg_right hlam' (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg hd hn]
    rw [hid]
    apply (abs_add_le _ _).trans
    change _ ≤ 24 * d * quad (K y) v
    linarith [mul_nonneg hd (hKpos y v)]
  /- @proof-region region.target-node.session.a0db251623bb4bec end -/

end Statlib.Imported

