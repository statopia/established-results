import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_4197509073_ddcdc5dc : ∀ {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : TensorFrame k E)
    (lamGEO lamAR φ : ℝ) (t : Fin k) (I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hlamGEO : 0 ≤ lamGEO) (hlamAR : 0 ≤ lamAR)
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g)),
    ∃ B : E → E → ℝ,
      (∀ (M1 M2 H : E), B (M1 + M2) H = B M1 H + B M2 H) ∧
      (∀ (c : ℝ) (M H : E), B (c • M) H = c * B M H) ∧
      (∀ (M H1 H2 : E), B M (H1 + H2) = B M H1 + B M H2) ∧
      (∀ (c : ℝ) (M H : E), B M (c • H) = c * B M H) ∧
      (∀ M : E, B M M = Qpen F lamGEO lamAR I_GEO φ t Lg M) ∧
      (∀ M H : E,
        Qpen F lamGEO lamAR I_GEO φ t Lg (M + H)
          = Qpen F lamGEO lamAR I_GEO φ t Lg M + 2 * B M H
            + Qpen F lamGEO lamAR I_GEO φ t Lg H) ∧
      (∀ M H : E, B M H = B H M) ∧
      (∀ M : E, 0 ≤ Qpen F lamGEO lamAR I_GEO φ t Lg M) ∧
      Qpen F lamGEO lamAR I_GEO φ t Lg 0 = 0 ∧
      (∀ M H : E,
        (B M H) ^ 2 ≤ Qpen F lamGEO lamAR I_GEO φ t Lg M
          * Qpen F lamGEO lamAR I_GEO φ t Lg H) := by
  /- @proof-region region.target-node.session.0250af4090623a44 begin -/
  intro k E instA instB F lamGEO lamAR φ t I_GEO Lg hlamGEO hlamAR hLg
  let geoBilin : {m n : ℕ} → Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ →
      Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun {m n} L A A' =>
      ∑ j : Fin n, (fun i : Fin m => A i j) ⬝ᵥ (L.mulVec (fun i : Fin m => A' i j))
  let arD : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ →
      Matrix (Fin (F.nrows t - 1)) (Fin (F.ncols t)) ℝ :=
    fun A => fun i j => A ⟨i.1 + 1, by omega⟩ j - φ * A ⟨i.1, by omega⟩ j
  let arBilin : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ →
      Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ → ℝ :=
    fun A A' => ∑ i : Fin (F.nrows t - 1), ∑ j : Fin (F.ncols t), arD A i j * arD A' i j
  have arD_add : ∀ A₁ A₂ : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ,
      arD (A₁ + A₂) = arD A₁ + arD A₂ := by
    intro A₁ A₂
    ext i j
    simp only [arD, Matrix.add_apply, mul_add]
    ring
  have arD_smul : ∀ (c : ℝ) (A : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ),
      arD (c • A) = c • arD A := by
    intro c A
    ext i j
    simp only [arD, Matrix.smul_apply, smul_eq_mul]
    ring
  have HarDiag : ∀ A : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ,
      arBilin A A = arPen φ A := by
    intro A
    simp only [arBilin, arPen, arD, pow_two]
  have HarSymm : ∀ A A' : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ,
      arBilin A A' = arBilin A' A := by
    intro A A'
    simp only [arBilin]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
  have HarNonneg : ∀ A : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ,
      0 ≤ arBilin A A := by
    intro A
    simp only [arBilin]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (arD A i j)))
  have HarAddL : ∀ (A₁ A₂ A' : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ),
      arBilin (A₁ + A₂) A' = arBilin A₁ A' + arBilin A₂ A' := by
    intro A₁ A₂ A'
    simp only [arBilin, arD_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have HarAddR : ∀ (A A₁ A₂ : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ),
      arBilin A (A₁ + A₂) = arBilin A A₁ + arBilin A A₂ := by
    intro A A₁ A₂
    simp only [arBilin, arD_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have HarSmulL : ∀ (c : ℝ) (A A' : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ),
      arBilin (c • A) A' = c * arBilin A A' := by
    intro c A A'
    have key : ∑ i, ∑ j, (c * arD A i j) * arD A' i j = c * arBilin A A' := by
      rw [show arBilin A A' = ∑ i, ∑ j, arD A i j * arD A' i j from rfl]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [show arBilin (c • A) A' = ∑ i, ∑ j, (c * arD A i j) * arD A' i j from by
      simp only [arBilin, arD_smul, Matrix.smul_apply, smul_eq_mul]]
    exact key
  have HarSmulR : ∀ (c : ℝ) (A A' : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ),
      arBilin A (c • A') = c * arBilin A A' := by
    intro c A A'
    have key : ∑ i, ∑ j, arD A i j * (c * arD A' i j) = c * arBilin A A' := by
      rw [show arBilin A A' = ∑ i, ∑ j, arD A i j * arD A' i j from rfl]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [show arBilin A (c • A') = ∑ i, ∑ j, arD A i j * (c * arD A' i j) from by
      simp only [arBilin, arD_smul, Matrix.smul_apply, smul_eq_mul]]
    exact key
  let Geo : E → E → ℝ := fun M H => ∑ g ∈ I_GEO, geoBilin (Lg g) (F.unf g M) (F.unf g H)
  let Ar : E → E → ℝ := fun M H => arBilin (F.unf t M) (F.unf t H)
  let B : E → E → ℝ := fun M H => lamGEO * Geo M H + lamAR * Ar M H
  have HgeoNonneg : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ), L.PosSemidef →
      ∀ A : Matrix (Fin m) (Fin n) ℝ, 0 ≤ geoBilin L A A := by
    intro m n L hL A
    simp only [geoBilin]
    refine Finset.sum_nonneg (fun j _ => ?_)
    simpa using hL.dotProduct_mulVec_nonneg (fun i => A i j)
  have HgeoExp : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (A A' : Matrix (Fin m) (Fin n) ℝ),
      geoBilin L A A' = ∑ a : Fin n, ∑ b : Fin m, ∑ c : Fin m, A b a * L b c * A' c a := by
    intro m n L A A'
    simp only [geoBilin, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  have Hgeo_trace : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
      (A A' : Matrix (Fin m) (Fin n) ℝ),
      geoBilin L A A' = Matrix.trace (Matrix.transpose A * L * A') := by
    intro m n L A A'
    have hR : Matrix.trace (Matrix.transpose A * L * A')
        = ∑ a : Fin n, ∑ b : Fin m, ∑ c : Fin m, A b a * L b c * A' c a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
    rw [HgeoExp L A A', hR]
  have HgeoDiag : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ),
      geoBilin L A A = geoQuad L A := by
    intro m n L A
    simp only [geoQuad]
    rw [Hgeo_trace]
  have HpsdTranspose : ∀ {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ), L.PosSemidef →
      Matrix.transpose L = L := by
    intro m L hL
    have hh : L.IsHermitian := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hL).1
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial L, hh.eq]
  have HgeoSymm : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ), L.PosSemidef →
      ∀ A A' : Matrix (Fin m) (Fin n) ℝ, geoBilin L A A' = geoBilin L A' A := by
    intro m n L hL A A'
    have hLt : Matrix.transpose L = L := HpsdTranspose L hL
    have htrT : ∀ X : Matrix (Fin n) (Fin n) ℝ,
        Matrix.trace (Matrix.transpose X) = Matrix.trace X := by
      intro X; simp only [Matrix.trace, Matrix.diag, Matrix.transpose_apply]
    rw [Hgeo_trace, Hgeo_trace]
    calc Matrix.trace (Matrix.transpose A * L * A')
        = Matrix.trace (Matrix.transpose (Matrix.transpose A * L * A')) := (htrT _).symm
      _ = Matrix.trace (Matrix.transpose A' * Matrix.transpose L * A) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.trace (Matrix.transpose A' * L * A) := by rw [hLt]
  have HgeoAddL : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
      (A₁ A₂ A' : Matrix (Fin m) (Fin n) ℝ),
      geoBilin L (A₁ + A₂) A' = geoBilin L A₁ A' + geoBilin L A₂ A' := by
    intro m n L A₁ A₂ A'
    simp only [HgeoExp, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have HgeoAddR : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
      (A A₁ A₂ : Matrix (Fin m) (Fin n) ℝ),
      geoBilin L A (A₁ + A₂) = geoBilin L A A₁ + geoBilin L A A₂ := by
    intro m n L A A₁ A₂
    simp only [HgeoExp, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have HgeoSmulL : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
      (A A' : Matrix (Fin m) (Fin n) ℝ),
      geoBilin L (c • A) A' = c * geoBilin L A A' := by
    intro m n L c A A'
    simp only [HgeoExp, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c' _ => ?_)))
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have HgeoSmulR : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
      (A A' : Matrix (Fin m) (Fin n) ℝ),
      geoBilin L A (c • A') = c * geoBilin L A A' := by
    intro m n L c A A'
    simp only [HgeoExp, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c' _ => ?_)))
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have HgeoExpand : ∀ {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ), L.PosSemidef →
      ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
      geoQuad L (X + Y) = geoQuad L X + 2 * geoBilin L X Y + geoQuad L Y := by
    intro m n L hL X Y
    simp only [← HgeoDiag]
    simp only [HgeoAddL, HgeoAddR]
    simp only [HgeoSymm L hL Y X]
    ring
  have HarExpand : ∀ X Y : Matrix (Fin (F.nrows t)) (Fin (F.ncols t)) ℝ,
      arPen φ (X + Y) = arPen φ X + 2 * arBilin X Y + arPen φ Y := by
    intro X Y
    simp only [← HarDiag]
    simp only [HarAddL, HarAddR]
    simp only [HarSymm Y X]
    ring
  have HGeoAddL : ∀ M1 M2 H : E, Geo (M1 + M2) H = Geo M1 H + Geo M2 H := by
    intro M1 M2 H
    simp only [Geo, map_add, HgeoAddL, Finset.sum_add_distrib]
  have HGeoAddR : ∀ M H1 H2 : E, Geo M (H1 + H2) = Geo M H1 + Geo M H2 := by
    intro M H1 H2
    simp only [Geo, map_add, HgeoAddR, Finset.sum_add_distrib]
  have HGeoSmulL : ∀ (c : ℝ) (M H : E), Geo (c • M) H = c * Geo M H := by
    intro c M H
    simp only [Geo, map_smul, HgeoSmulL, Finset.mul_sum]
  have HGeoSmulR : ∀ (c : ℝ) (M H : E), Geo M (c • H) = c * Geo M H := by
    intro c M H
    simp only [Geo, map_smul, HgeoSmulR, Finset.mul_sum]
  have HArAddL : ∀ M1 M2 H : E, Ar (M1 + M2) H = Ar M1 H + Ar M2 H := by
    intro M1 M2 H
    simp only [Ar, map_add, HarAddL]
  have HArAddR : ∀ M H1 H2 : E, Ar M (H1 + H2) = Ar M H1 + Ar M H2 := by
    intro M H1 H2
    simp only [Ar, map_add, HarAddR]
  have HArSmulL : ∀ (c : ℝ) (M H : E), Ar (c • M) H = c * Ar M H := by
    intro c M H
    simp only [Ar, map_smul, HarSmulL]
  have HArSmulR : ∀ (c : ℝ) (M H : E), Ar M (c • H) = c * Ar M H := by
    intro c M H
    simp only [Ar, map_smul, HarSmulR]
  have HBaddL : ∀ M1 M2 H : E, B (M1 + M2) H = B M1 H + B M2 H := by
    intro M1 M2 H
    simp only [B, HGeoAddL, HArAddL]
    ring
  have HBsmulL : ∀ (c : ℝ) (M H : E), B (c • M) H = c * B M H := by
    intro c M H
    simp only [B, HGeoSmulL, HArSmulL]
    ring
  have HBaddR : ∀ M H1 H2 : E, B M (H1 + H2) = B M H1 + B M H2 := by
    intro M H1 H2
    simp only [B, HGeoAddR, HArAddR]
    ring
  have HBsmulR : ∀ (c : ℝ) (M H : E), B M (c • H) = c * B M H := by
    intro c M H
    simp only [B, HGeoSmulR, HArSmulR]
    ring
  have h1 : ∀ M : E, B M M = Qpen F lamGEO lamAR I_GEO φ t Lg M := by
    intro M
    simp only [B, Geo, Ar, Qpen, RGEO, RAR, HgeoDiag, HarDiag]
  have h2 : ∀ M H : E,
      Qpen F lamGEO lamAR I_GEO φ t Lg (M + H)
        = Qpen F lamGEO lamAR I_GEO φ t Lg M + 2 * B M H
          + Qpen F lamGEO lamAR I_GEO φ t Lg H := by
    intro M H
    have hG : (∑ g ∈ I_GEO, geoQuad (Lg g) (F.unf g (M + H)))
        = ∑ g ∈ I_GEO, (geoQuad (Lg g) (F.unf g M)
            + 2 * geoBilin (Lg g) (F.unf g M) (F.unf g H)
            + geoQuad (Lg g) (F.unf g H)) :=
      Finset.sum_congr rfl (fun g hg => by rw [map_add, HgeoExpand (Lg g) (hLg g hg)])
    have hA : arPen φ (F.unf t (M + H))
        = arPen φ (F.unf t M) + 2 * arBilin (F.unf t M) (F.unf t H)
          + arPen φ (F.unf t H) := by
      rw [map_add, HarExpand]
    have hSum : (∑ g ∈ I_GEO, (geoQuad (Lg g) (F.unf g M)
          + 2 * geoBilin (Lg g) (F.unf g M) (F.unf g H)
          + geoQuad (Lg g) (F.unf g H)))
        = (∑ g ∈ I_GEO, geoQuad (Lg g) (F.unf g M))
          + 2 * (∑ g ∈ I_GEO, geoBilin (Lg g) (F.unf g M) (F.unf g H))
          + (∑ g ∈ I_GEO, geoQuad (Lg g) (F.unf g H)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Qpen, RGEO, RAR, B, Geo, Ar]
    rw [hG, hA, hSum]
    ring
  have h3 : ∀ M H : E, B M H = B H M := by
    intro M H
    have hGeoS : Geo M H = Geo H M := by
      simp only [Geo]
      exact Finset.sum_congr rfl (fun g hg =>
        HgeoSymm (Lg g) (hLg g hg) (F.unf g M) (F.unf g H))
    have hArS : Ar M H = Ar H M := by
      simp only [Ar]
      exact HarSymm (F.unf t M) (F.unf t H)
    simp only [B, hGeoS, hArS]
  have h4 : ∀ M : E, 0 ≤ Qpen F lamGEO lamAR I_GEO φ t Lg M := by
    intro M
    have hG : 0 ≤ ∑ g ∈ I_GEO, geoQuad (Lg g) (F.unf g M) := by
      refine Finset.sum_nonneg (fun g hg => ?_)
      rw [← HgeoDiag]
      exact HgeoNonneg (Lg g) (hLg g hg) (F.unf g M)
    have hA : 0 ≤ arPen φ (F.unf t M) := by
      rw [← HarDiag]
      exact HarNonneg (F.unf t M)
    simp only [Qpen, RGEO, RAR]
    exact add_nonneg (mul_nonneg hlamGEO hG) (mul_nonneg hlamAR hA)
  have h5 : Qpen F lamGEO lamAR I_GEO φ t Lg 0 = 0 := by
    rw [← h1 0]
    simpa using HBsmulL 0 (0 : E) (0 : E)
  have h6 : ∀ M H : E,
      B M H ^ 2 ≤ Qpen F lamGEO lamAR I_GEO φ t Lg M * Qpen F lamGEO lamAR I_GEO φ t Lg H := by
    intro M H
    have hquad : ∀ s : ℝ,
        0 ≤ s ^ 2 * Qpen F lamGEO lamAR I_GEO φ t Lg M + 2 * s * (B M H)
          + Qpen F lamGEO lamAR I_GEO φ t Lg H := by
      intro s
      have hptm : Qpen F lamGEO lamAR I_GEO φ t Lg (s • M)
          = s ^ 2 * Qpen F lamGEO lamAR I_GEO φ t Lg M := by
        rw [← h1 (s • M), ← h1 M]
        calc B (s • M) (s • M) = s * B M (s • M) := HBsmulL s M (s • M)
          _ = s * (s * B M M) := by rw [HBsmulR]
          _ = s ^ 2 * B M M := by ring
      have hnonneg := h4 (s • M + H)
      rw [h2 (s • M) H, hptm, HBsmulL] at hnonneg
      linarith [hnonneg]
    have ha : 0 ≤ Qpen F lamGEO lamAR I_GEO φ t Lg M := h4 M
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb : B M H = 0 := by
        by_contra hbne
        have hq := hquad (-(Qpen F lamGEO lamAR I_GEO φ t Lg H + 1) / (2 * B M H))
        rw [← ha0] at hq
        simp only [mul_zero, zero_add] at hq
        have hval : 2 * (-(Qpen F lamGEO lamAR I_GEO φ t Lg H + 1) / (2 * B M H)) * (B M H)
            + Qpen F lamGEO lamAR I_GEO φ t Lg H = -1 := by
          have h2ne : (2 : ℝ) * B M H ≠ 0 := mul_ne_zero (by norm_num) hbne
          field_simp
          ring
        rw [hval] at hq
        linarith
      rw [hb, ← ha0]
      simp
    · have hne : Qpen F lamGEO lamAR I_GEO φ t Lg M ≠ 0 := ne_of_gt hapos
      have hkey := mul_nonneg hapos.le (hquad (-(B M H) / Qpen F lamGEO lamAR I_GEO φ t Lg M))
      have heq : Qpen F lamGEO lamAR I_GEO φ t Lg M * ((-(B M H) / Qpen F lamGEO lamAR I_GEO φ t Lg M) ^ 2 * Qpen F lamGEO lamAR I_GEO φ t Lg M + 2 * (-(B M H) / Qpen F lamGEO lamAR I_GEO φ t Lg M) * (B M H) + Qpen F lamGEO lamAR I_GEO φ t Lg H) = Qpen F lamGEO lamAR I_GEO φ t Lg M * Qpen F lamGEO lamAR I_GEO φ t Lg H - (B M H) ^ 2 := by
        field_simp
        ring
      rw [heq] at hkey
      linarith [hkey]
  exact ⟨B, HBaddL, HBsmulL, HBaddR, HBsmulR, h1, h2, h3, h4, h5, h6⟩
  /- @proof-region region.target-node.session.0250af4090623a44 end -/

end Statlib.Imported
