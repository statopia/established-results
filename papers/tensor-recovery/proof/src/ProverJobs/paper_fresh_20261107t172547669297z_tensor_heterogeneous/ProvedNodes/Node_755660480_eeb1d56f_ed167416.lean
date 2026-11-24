import Statlib.HighDim.MatrixAnalysis.FrobeniusNormSvdRelation
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_755660480_eeb1d56f : ∀ {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : TensorFrame k E) (I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g))
    (lamGEO lamAR phi : ℝ) (t : Fin k)
    (hlamGEO : 0 ≤ lamGEO) (hlamAR : 0 ≤ lamAR),
    (∀ A B' : E,
        Bpen F lamGEO lamAR I_GEO phi t Lg A B' =
          lamGEO * (∑ g ∈ I_GEO,
              Matrix.trace (Matrix.transpose (F.unf g A) * Lg g * F.unf g B'))
            + lamAR * (∑ i : Fin (F.nrows t - 1), ∑ j : Fin (F.ncols t),
                ((F.unf t A) ⟨i.1 + 1, by omega⟩ j - phi * (F.unf t A) ⟨i.1, by omega⟩ j)
                  * ((F.unf t B') ⟨i.1 + 1, by omega⟩ j
                      - phi * (F.unf t B') ⟨i.1, by omega⟩ j)))
    ∧ (∀ A B' : E,
        Bpen F lamGEO lamAR I_GEO phi t Lg A B' = Bpen F lamGEO lamAR I_GEO phi t Lg B' A)
    ∧ (∀ A1 A2 B' : E,
        Bpen F lamGEO lamAR I_GEO phi t Lg (A1 + A2) B'
          = Bpen F lamGEO lamAR I_GEO phi t Lg A1 B'
            + Bpen F lamGEO lamAR I_GEO phi t Lg A2 B')
    ∧ (∀ A B1 B2 : E,
        Bpen F lamGEO lamAR I_GEO phi t Lg A (B1 + B2)
          = Bpen F lamGEO lamAR I_GEO phi t Lg A B1
            + Bpen F lamGEO lamAR I_GEO phi t Lg A B2)
    ∧ (∀ (c : ℝ) (A B' : E),
        Bpen F lamGEO lamAR I_GEO phi t Lg (c • A) B'
          = c * Bpen F lamGEO lamAR I_GEO phi t Lg A B')
    ∧ (∀ (c : ℝ) (A B' : E),
        Bpen F lamGEO lamAR I_GEO phi t Lg A (c • B')
          = c * Bpen F lamGEO lamAR I_GEO phi t Lg A B')
    ∧ (∀ M : E,
        Bpen F lamGEO lamAR I_GEO phi t Lg M M = Qpen F lamGEO lamAR I_GEO phi t Lg M)
    ∧ (∀ M : E, 0 ≤ Bpen F lamGEO lamAR I_GEO phi t Lg M M)
    ∧ (∀ M : E, 0 ≤ Qpen F lamGEO lamAR I_GEO phi t Lg M)
    ∧ (∀ A B' : E,
        |Bpen F lamGEO lamAR I_GEO phi t Lg A B'|
          ≤ Real.sqrt (Bpen F lamGEO lamAR I_GEO phi t Lg A A)
              * Real.sqrt (Bpen F lamGEO lamAR I_GEO phi t Lg B' B'))
    ∧ (∀ M H : E,
        Qpen F lamGEO lamAR I_GEO phi t Lg (M + H)
          = Qpen F lamGEO lamAR I_GEO phi t Lg M
            + 2 * Bpen F lamGEO lamAR I_GEO phi t Lg M H
            + Qpen F lamGEO lamAR I_GEO phi t Lg H)
    ∧ (∀ M M2 Delta : E, M2 = M + Delta →
        Bpen F lamGEO lamAR I_GEO phi t Lg M2 Delta
            - Bpen F lamGEO lamAR I_GEO phi t Lg M Delta
            = Bpen F lamGEO lamAR I_GEO phi t Lg Delta Delta
          ∧ Bpen F lamGEO lamAR I_GEO phi t Lg Delta Delta
              = Qpen F lamGEO lamAR I_GEO phi t Lg Delta) := by
  /- @proof-region region.target-node.session.18709d54154fc990 begin -/
  intro k E _ _ F I_GEO Lg hLg lamGEO lamAR φ t hlamGEO hlamAR
  let Q : E → ℝ := Qpen F lamGEO lamAR I_GEO φ t Lg
  have pQ : Q = Qpen F lamGEO lamAR I_GEO φ t Lg := by simp only [Q]
  let TI : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun {m n} X Y => Statlib.HighDim.MatrixAnalysis.traceInner X Y
  let D : E →ₗ[ℝ] Matrix (Fin (F.nrows t - 1)) (Fin (F.ncols t)) ℝ :=
    { toFun := fun A i j =>
        (F.unf t A) ⟨i.1 + 1, by omega⟩ j - φ * (F.unf t A) ⟨i.1, by omega⟩ j
      map_add' := by
        intro A A1
        ext i j
        simp only [map_add]
        simp
        ring
      map_smul' := by
        intro c A
        ext i j
        simp only [map_smul]
        simp
        ring }
  have hD : ∀ A : E, D A = fun i j =>
      (F.unf t A) ⟨i.1 + 1, by omega⟩ j - φ * (F.unf t A) ⟨i.1, by omega⟩ j := by
    intro A
    dsimp only [D]
    rfl
  let B : E → E → ℝ := fun A B1 =>
      lamGEO * (∑ g ∈ I_GEO, TI ((F.unf g) A) ((Lg g) * (F.unf g) B1))
        + lamAR * TI (D A) (D B1)
  have hTI : ∀ {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ), TI X Y = (X.transpose * Y).trace := by
    intro m n X Y
    dsimp only [TI, Statlib.HighDim.MatrixAnalysis.traceInner]
  have hBval : B = fun A B1 =>
      lamGEO * (∑ g ∈ I_GEO, TI ((F.unf g) A) ((Lg g) * (F.unf g) B1))
        + lamAR * TI (D A) (D B1) := by
    funext A B1
    simp only [B, TI]
  have hTIsymm : ∀ {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ), TI X Y = TI Y X := by
    intro m n X Y
    calc TI X Y = (X.transpose * Y).trace := hTI X Y
      _ = ((X.transpose * Y).transpose).trace := (Matrix.trace_transpose _).symm
      _ = (Y.transpose * X).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = TI Y X := (hTI Y X).symm
  have hTIadd : ∀ {m n : ℕ} (X X' Y : Matrix (Fin m) (Fin n) ℝ),
      TI (X + X') Y = TI X Y + TI X' Y := by
    intro m n X X' Y
    simp only [hTI, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  have hTIsmul : ∀ {m n : ℕ} (c : ℝ) (X Y : Matrix (Fin m) (Fin n) ℝ),
      TI (c • X) Y = c * TI X Y := by
    intro m n c X Y
    simp only [hTI, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hPsymm : ∀ {N M : ℕ} (L : Matrix (Fin N) (Fin N) ℝ), L.PosSemidef →
      ∀ (X Y : Matrix (Fin N) (Fin M) ℝ), TI X (L * Y) = TI Y (L * X) := by
    intro N M L hL X Y
    have hLt : L.transpose = L := by
      ext i j
      have h := Matrix.IsHermitian.apply hL.1 j i
      simpa using h.symm
    calc TI X (L * Y) = (X.transpose * (L * Y)).trace := hTI X (L * Y)
      _ = ((X.transpose * (L * Y)).transpose).trace := (Matrix.trace_transpose _).symm
      _ = (Y.transpose * L.transpose * X).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (Y.transpose * (L * X)).trace := by rw [hLt, Matrix.mul_assoc]
      _ = TI Y (L * X) := (hTI Y (L * X)).symm
  have hBadd1 : ∀ A A1 B1 : E, B (A + A1) B1 = B A B1 + B A1 B1 := by
    intro A A1 B1
    rw [hBval]
    simp only []
    have hs : (∑ g ∈ I_GEO, TI ((F.unf g) (A + A1)) ((Lg g) * (F.unf g) B1))
        = (∑ g ∈ I_GEO, TI ((F.unf g) A) ((Lg g) * (F.unf g) B1))
          + (∑ g ∈ I_GEO, TI ((F.unf g) A1) ((Lg g) * (F.unf g) B1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun g _ => by rw [map_add, hTIadd])
    have hd : TI (D (A + A1)) (D B1) = TI (D A) (D B1) + TI (D A1) (D B1) := by
      rw [map_add, hTIadd]
    rw [hs, hd]
    ring
  have hBsymm : ∀ A B1 : E, B A B1 = B B1 A := by
    intro A B1
    rw [hBval]
    simp only []
    have hs : (∑ g ∈ I_GEO, TI ((F.unf g) A) ((Lg g) * (F.unf g) B1))
        = ∑ g ∈ I_GEO, TI ((F.unf g) B1) ((Lg g) * (F.unf g) A) :=
      Finset.sum_congr rfl (fun g hg => hPsymm (Lg g) (hLg g hg) ((F.unf g) A) ((F.unf g) B1))
    have hd : TI (D A) (D B1) = TI (D B1) (D A) := hTIsymm (D A) (D B1)
    rw [hs, hd]
  have hBsmul : ∀ (c : ℝ) (A B1 : E), B (c • A) B1 = c * B A B1 := by
    intro c A B1
    rw [hBval]
    simp only []
    have hs : (∑ g ∈ I_GEO, TI ((F.unf g) (c • A)) ((Lg g) * (F.unf g) B1))
        = c * ∑ g ∈ I_GEO, TI ((F.unf g) A) ((Lg g) * (F.unf g) B1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => by rw [map_smul, hTIsmul])
    have hd : TI (D (c • A)) (D B1) = c * TI (D A) (D B1) := by
      rw [map_smul, hTIsmul]
    rw [hs, hd]
    ring
  have hBadd2 : ∀ A B1 B2 : E, B A (B1 + B2) = B A B1 + B A B2 := by
    intro A B1 B2
    rw [hBsymm A (B1 + B2), hBadd1 B1 B2 A, hBsymm B1 A, hBsymm B2 A]
  have hBsmul2 : ∀ (c : ℝ) (A B1 : E), B A (c • B1) = c * B A B1 := by
    intro c A B1
    rw [hBsymm A (c • B1), hBsmul, hBsymm B1 A]
  have hgeo : ∀ {N M : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin M) ℝ),
      geoQuad L X = TI X (L * X) := by
    intro N M L X
    calc geoQuad L X = (X.transpose * L * X).trace := rfl
      _ = (X.transpose * (L * X)).trace := by rw [Matrix.mul_assoc]
      _ = TI X (L * X) := (hTI X (L * X)).symm
  have hTIself : ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ),
      TI X X = ∑ i, ∑ j, X i j ^ 2 := by
    intro m n X
    calc TI X X = (X.transpose * X).trace := hTI X X
      _ = ∑ i, ∑ j, X i j ^ 2 :=
            (Statlib.HighDim.MatrixAnalysis.frobenius_norm_svd_relation X).2.2
  have harPen_eq : ∀ A : E, arPen φ ((F.unf t) A) = TI (D A) (D A) := by
    intro A
    rw [hTIself, hD A]
    simp only [arPen]
  have hgeo_nonneg : ∀ {N M : ℕ} (L : Matrix (Fin N) (Fin N) ℝ), L.PosSemidef →
      ∀ X : Matrix (Fin N) (Fin M) ℝ, 0 ≤ geoQuad L X := by
    intro N M L hL X
    have hXt : X.conjTranspose = X.transpose := by
      ext i j
      rw [Matrix.conjTranspose_apply X j i, Matrix.transpose_apply]
      simp
    have hPSD : (X.conjTranspose * L * X).PosSemidef := hL.conjTranspose_mul_mul_same X
    have hPSD' : (X.transpose * L * X).PosSemidef := by
      rw [← hXt]
      exact hPSD
    calc (0 : ℝ) ≤ (X.transpose * L * X).trace := hPSD'.trace_nonneg
      _ = geoQuad L X := rfl
  have harPen_nonneg : ∀ A : E, 0 ≤ arPen φ ((F.unf t) A) := by
    intro A
    rw [harPen_eq A, hTIself]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hBQ : ∀ M : E, B M M = Q M := by
    intro M
    rw [hBval, pQ]
    simp only []
    have h1 : (∑ g ∈ I_GEO, TI ((F.unf g) M) ((Lg g) * (F.unf g) M))
        = ∑ g ∈ I_GEO, geoQuad (Lg g) ((F.unf g) M) :=
      Finset.sum_congr rfl (fun g _ => (hgeo (Lg g) ((F.unf g) M)).symm)
    have h2 : TI (D M) (D M) = arPen φ ((F.unf t) M) := (harPen_eq M).symm
    rw [h1, h2]
    simp only [Qpen, RGEO, RAR]
  have hBnonneg : ∀ M : E, 0 ≤ B M M := by
    intro M
    rw [hBQ M, pQ]
    simp only [Qpen, RGEO, RAR]
    refine add_nonneg ?_ ?_
    · exact mul_nonneg hlamGEO
        (Finset.sum_nonneg (fun g hg => hgeo_nonneg (Lg g) (hLg g hg) ((F.unf g) M)))
    · exact mul_nonneg hlamAR (harPen_nonneg M)
  have hexp : ∀ M H : E, Q (M + H) = Q M + 2 * B M H + Q H := by
    intro M H
    have e1 : B (M + H) (M + H) = B M M + B M H + B H M + B H H := by
      rw [hBadd1 M H (M + H), hBadd2 M M H, hBadd2 H M H]
      ring
    calc Q (M + H) = B (M + H) (M + H) := (hBQ (M + H)).symm
      _ = B M M + B M H + B H M + B H H := e1
      _ = Q M + 2 * B M H + Q H := by rw [hBsymm H M, hBQ M, hBQ H]; ring
  have hlast : ∀ M M1 Delta : E, M1 = M + Delta →
      B M1 Delta - B M Delta = B Delta Delta ∧ B Delta Delta = Q Delta := by
    intro M M1 Delta hM
    subst hM
    refine ⟨?_, hBQ Delta⟩
    rw [hBadd1 M Delta Delta]
    ring
  have hCS : ∀ A B1 : E, |B A B1| ≤ Real.sqrt (B A A) * Real.sqrt (B B1 B1) := by
    intro A B1
    have hAnn : 0 ≤ B A A := hBnonneg A
    have hBnn : 0 ≤ B B1 B1 := hBnonneg B1
    rcases eq_or_lt_of_le hBnn with hzero | hpos
    · have hzero' : B B1 B1 = 0 := hzero.symm
      have hz : B A B1 = 0 := by
        by_contra hne
        have hquad : ∀ s : ℝ, 0 ≤ B A A + 2 * s * B A B1 := by
          intro s
          have h := hBnonneg (A + s • B1)
          have e : B (A + s • B1) (A + s • B1) = B A A + 2 * s * B A B1 := by
            have e1 : B (A + s • B1) (A + s • B1)
                = B A A + B A (s • B1) + (B (s • B1) A + B (s • B1) (s • B1)) := by
              rw [hBadd1 A (s • B1) (A + s • B1), hBadd2 A A (s • B1),
                  hBadd2 (s • B1) A (s • B1)]
            have e3 : B (s • B1) A = s * B A B1 := by rw [hBsmul, hBsymm B1 A]
            have e4 : B (s • B1) (s • B1) = s * (s * B B1 B1) := by rw [hBsmul, hBsmul2]
            rw [e1, e4, hBsmul2 s A B1, e3, hzero']
            ring
          rwa [e] at h
        have hs := hquad (-(B A A + 1) / (2 * B A B1))
        have he : 2 * (-(B A A + 1) / (2 * B A B1)) * B A B1 = -(B A A + 1) := by
          field_simp
        rw [he] at hs
        linarith
      rw [hz]
      simp only [abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hquad : ∀ s : ℝ, 0 ≤ B A A + 2 * s * B A B1 + s ^ 2 * B B1 B1 := by
        intro s
        have h := hBnonneg (A + s • B1)
        have e : B (A + s • B1) (A + s • B1)
            = B A A + 2 * s * B A B1 + s ^ 2 * B B1 B1 := by
          have e1 : B (A + s • B1) (A + s • B1)
              = B A A + B A (s • B1) + (B (s • B1) A + B (s • B1) (s • B1)) := by
            rw [hBadd1 A (s • B1) (A + s • B1), hBadd2 A A (s • B1),
                hBadd2 (s • B1) A (s • B1)]
          have e3 : B (s • B1) A = s * B A B1 := by rw [hBsmul, hBsymm B1 A]
          have e4 : B (s • B1) (s • B1) = s * (s * B B1 B1) := by rw [hBsmul, hBsmul2]
          rw [e1, e4, hBsmul2 s A B1, e3]
          ring
        rwa [e] at h
      have hs := hquad (-(B A B1) / B B1 B1)
      have hmain : 0 ≤ B A A - (B A B1) ^ 2 / B B1 B1 := by
        have hq : 2 * (-(B A B1) / B B1 B1) * B A B1
            + (-(B A B1) / B B1 B1) ^ 2 * B B1 B1 = -((B A B1) ^ 2 / B B1 B1) := by
          field_simp
          ring
        have hq2 : B A A + (2 * (-(B A B1) / B B1 B1) * B A B1
              + (-(B A B1) / B B1 B1) ^ 2 * B B1 B1)
            = B A A - (B A B1) ^ 2 / B B1 B1 := by
          rw [hq]
          ring
        linarith [hs, hq2]
      have h5 : (B A A - (B A B1) ^ 2 / B B1 B1) * (B B1 B1)
          = B A A * (B B1 B1) - (B A B1) ^ 2 := by
        field_simp
      have h6 : 0 ≤ B A A * (B B1 B1) - (B A B1) ^ 2 := by
        have h7 := mul_nonneg hmain (le_of_lt hpos)
        rwa [h5] at h7
      have hle : Real.sqrt ((B A B1) ^ 2) ≤ Real.sqrt (B A A * (B B1 B1)) := by
        apply Real.sqrt_le_sqrt
        linarith
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hAnn] at hle
      exact hle
  have hTIexpand : ∀ {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ),
      TI X Y = ∑ i, ∑ j, X i j * Y i j := by
    intro m n X Y
    rw [hTI]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    conv_lhs => rw [Finset.sum_comm]
  have hgeoform : ∀ {N M : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (X Y : Matrix (Fin N) (Fin M) ℝ),
      TI X (L * Y) = Matrix.trace (Matrix.transpose X * L * Y) := by
    intro N M L X Y
    rw [hTI, Matrix.mul_assoc]
  have hARexpand : ∀ A B1 : E, TI (D A) (D B1)
      = ∑ i : Fin (F.nrows t - 1), ∑ j : Fin (F.ncols t),
          ((F.unf t A) ⟨i.1 + 1, by omega⟩ j - φ * (F.unf t A) ⟨i.1, by omega⟩ j)
            * ((F.unf t B1) ⟨i.1 + 1, by omega⟩ j
                - φ * (F.unf t B1) ⟨i.1, by omega⟩ j) := by
    intro A B1
    rw [hTIexpand, hD A, hD B1]
  have hBpenB : ∀ A B1 : E, Bpen F lamGEO lamAR I_GEO φ t Lg A B1 = B A B1 := by
    intro A B1
    simp only [Bpen, ← pQ]
    rw [hexp A B1]
    ring
  have hBpen : ∀ A B1 : E, Bpen F lamGEO lamAR I_GEO φ t Lg A B1
      = lamGEO * (∑ g ∈ I_GEO,
          Matrix.trace (Matrix.transpose (F.unf g A) * Lg g * F.unf g B1))
        + lamAR * (∑ i : Fin (F.nrows t - 1), ∑ j : Fin (F.ncols t),
            ((F.unf t A) ⟨i.1 + 1, by omega⟩ j - φ * (F.unf t A) ⟨i.1, by omega⟩ j)
              * ((F.unf t B1) ⟨i.1 + 1, by omega⟩ j
                  - φ * (F.unf t B1) ⟨i.1, by omega⟩ j)) := by
    intro A B1
    have h1 : (∑ g ∈ I_GEO, TI ((F.unf g) A) ((Lg g) * (F.unf g) B1))
        = ∑ g ∈ I_GEO, Matrix.trace (Matrix.transpose (F.unf g A) * Lg g * F.unf g B1) :=
      Finset.sum_congr rfl (fun g _ => hgeoform (Lg g) ((F.unf g) A) ((F.unf g) B1))
    rw [hBpenB A B1, hBval]
    simp only []
    rw [h1, hARexpand A B1]
  have hBpsymm : ∀ A B1 : E,
      Bpen F lamGEO lamAR I_GEO φ t Lg A B1 = Bpen F lamGEO lamAR I_GEO φ t Lg B1 A := by
    intro A B1
    rw [hBpenB A B1, hBpenB B1 A]
    exact hBsymm A B1
  have hBpadd1 : ∀ A1 A2 B1 : E,
      Bpen F lamGEO lamAR I_GEO φ t Lg (A1 + A2) B1
        = Bpen F lamGEO lamAR I_GEO φ t Lg A1 B1
          + Bpen F lamGEO lamAR I_GEO φ t Lg A2 B1 := by
    intro A1 A2 B1
    rw [hBpenB (A1 + A2) B1, hBpenB A1 B1, hBpenB A2 B1]
    exact hBadd1 A1 A2 B1
  have hBpadd2 : ∀ A B1 B2 : E,
      Bpen F lamGEO lamAR I_GEO φ t Lg A (B1 + B2)
        = Bpen F lamGEO lamAR I_GEO φ t Lg A B1
          + Bpen F lamGEO lamAR I_GEO φ t Lg A B2 := by
    intro A B1 B2
    rw [hBpenB A (B1 + B2), hBpenB A B1, hBpenB A B2]
    exact hBadd2 A B1 B2
  have hBpsmul1 : ∀ (c : ℝ) (A B1 : E),
      Bpen F lamGEO lamAR I_GEO φ t Lg (c • A) B1
        = c * Bpen F lamGEO lamAR I_GEO φ t Lg A B1 := by
    intro c A B1
    rw [hBpenB (c • A) B1, hBpenB A B1]
    exact hBsmul c A B1
  have hBpsmul2 : ∀ (c : ℝ) (A B1 : E),
      Bpen F lamGEO lamAR I_GEO φ t Lg A (c • B1)
        = c * Bpen F lamGEO lamAR I_GEO φ t Lg A B1 := by
    intro c A B1
    rw [hBpenB A (c • B1), hBpenB A B1]
    exact hBsmul2 c A B1
  have hBpdiag : ∀ M : E,
      Bpen F lamGEO lamAR I_GEO φ t Lg M M = Qpen F lamGEO lamAR I_GEO φ t Lg M := by
    intro M
    rw [hBpenB, hBQ M, pQ]
  have hBpnonneg : ∀ M : E, 0 ≤ Bpen F lamGEO lamAR I_GEO φ t Lg M M := by
    intro M
    rw [hBpenB]
    exact hBnonneg M
  have hQnonneg : ∀ M : E, 0 ≤ Qpen F lamGEO lamAR I_GEO φ t Lg M := by
    intro M
    rw [← pQ, ← hBQ M]
    exact hBnonneg M
  have hBpCS : ∀ A B1 : E, |Bpen F lamGEO lamAR I_GEO φ t Lg A B1|
      ≤ Real.sqrt (Bpen F lamGEO lamAR I_GEO φ t Lg A A)
          * Real.sqrt (Bpen F lamGEO lamAR I_GEO φ t Lg B1 B1) := by
    intro A B1
    rw [hBpenB A B1, hBpenB A A, hBpenB B1 B1]
    exact hCS A B1
  have hBpexp : ∀ M H : E, Qpen F lamGEO lamAR I_GEO φ t Lg (M + H)
      = Qpen F lamGEO lamAR I_GEO φ t Lg M
        + 2 * Bpen F lamGEO lamAR I_GEO φ t Lg M H
        + Qpen F lamGEO lamAR I_GEO φ t Lg H := by
    intro M H
    rw [← pQ, hBpenB]
    exact hexp M H
  have hBplast : ∀ M M2 Delta : E, M2 = M + Delta →
      Bpen F lamGEO lamAR I_GEO φ t Lg M2 Delta
          - Bpen F lamGEO lamAR I_GEO φ t Lg M Delta
          = Bpen F lamGEO lamAR I_GEO φ t Lg Delta Delta
        ∧ Bpen F lamGEO lamAR I_GEO φ t Lg Delta Delta
            = Qpen F lamGEO lamAR I_GEO φ t Lg Delta := by
    intro M M2 Delta hM
    have h := hlast M M2 Delta hM
    refine ⟨?_, ?_⟩
    · rw [hBpenB M2 Delta, hBpenB M Delta, hBpenB Delta Delta]
      exact h.1
    · rw [hBpenB, ← pQ]
      exact h.2
  exact ⟨hBpen, hBpsymm, hBpadd1, hBpadd2, hBpsmul1, hBpsmul2, hBpdiag, hBpnonneg,
    hQnonneg, hBpCS, hBpexp, hBplast⟩
  /- @proof-region region.target-node.session.18709d54154fc990 end -/

end Statlib.Imported
