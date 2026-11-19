import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes.Node_3857191264_3a2117c2_8979a228

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2934059137_d68116d1 : ∀ (Theta Theta1 Theta2 : Net)
    (hD : Theta.D = Theta1.D + Theta2.D)
    (hc : Theta1.p (Theta1.D + 1) = Theta2.p 0)
    (hp1 : ∀ k, k ≤ Theta1.D → Theta.p k = Theta1.p k)
    (hp2 : ∀ j, 1 ≤ j → j ≤ Theta2.D + 1 → Theta.p (Theta1.D + j) = Theta2.p j)
    (hW1 : ∀ k, k < Theta1.D →
      ∀ (e1 : Theta.p (k + 1) = Theta1.p (k + 1)) (e2 : Theta.p k = Theta1.p k),
        Theta.W k = (Theta1.W k).submatrix (finCongr e1) (finCongr e2))
    (hb1 : ∀ k, k < Theta1.D → ∀ (e : Theta.p (k + 1) = Theta1.p (k + 1)),
        Theta.b k = fun i => Theta1.b k (finCongr e i))
    (hW2 : ∀ (e1 : Theta.p (Theta1.D + 1) = Theta2.p 1)
      (e2 : Theta.p Theta1.D = Theta1.p Theta1.D),
        Theta.W Theta1.D =
          (Theta2.W 0 * (Theta1.W Theta1.D).submatrix (finCongr hc.symm) id).submatrix
            (finCongr e1) (finCongr e2))
    (hb2 : ∀ (e : Theta.p (Theta1.D + 1) = Theta2.p 1),
        Theta.b Theta1.D = fun i =>
          (Theta2.W 0 *ᵥ (fun m => Theta1.b Theta1.D (finCongr hc.symm m)) + Theta2.b 0)
            (finCongr e i))
    (hW3 : ∀ j, 1 ≤ j → j ≤ Theta2.D →
      ∀ (e1 : Theta.p ((Theta1.D + j) + 1) = Theta2.p (j + 1))
        (e2 : Theta.p (Theta1.D + j) = Theta2.p j),
        Theta.W (Theta1.D + j) = (Theta2.W j).submatrix (finCongr e1) (finCongr e2))
    (hb3 : ∀ j, 1 ≤ j → j ≤ Theta2.D →
      ∀ (e : Theta.p ((Theta1.D + j) + 1) = Theta2.p (j + 1)),
        Theta.b (Theta1.D + j) = fun i => Theta2.b j (finCongr e i)),
    Statlib.Imported.ssnpFactor Theta Theta1.D ≤
      Statlib.Imported.ssnpFactor Theta2 0 * Statlib.Imported.ssnpFactor Theta1 Theta1.D := by
  /- @proof-region region.target-node.session.e9e0769b1283a789 begin -/
  intro Theta Theta1 Theta2 hD hc hp1 hp2 hW1 hb1 hW2 hb2 hW3 hb3
  have hne : ∀ (Θ : Net) (k : ℕ), (admFamily Θ k).Nonempty := by
    intro Θ k
    cases k with
    | zero => exact ⟨Finset.univ, by simp [admFamily]⟩
    | succ k =>
        by_cases h : k = Θ.D
        · exact ⟨Finset.univ, by simp [admFamily, h]⟩
        · exact ⟨∅, by simp [admFamily, h, admissible]⟩
  have hbdd : ∀ (Θ : Net) (k : ℕ),
      BddAbove {r : ℝ | ∃ I ∈ admFamily Θ (k + 1), ∃ J ∈ admFamily Θ k,
        r = opNorm (subMat Θ k I J)} := by
    intro Θ k
    have hsub : {r : ℝ | ∃ I ∈ admFamily Θ (k + 1), ∃ J ∈ admFamily Θ k,
          r = opNorm (subMat Θ k I J)}
        ⊆ Set.image (fun p : Finset (Fin (Θ.p (k + 1))) × Finset (Fin (Θ.p k)) =>
            match p with | ⟨I, J⟩ => opNorm (subMat Θ k I J)) Set.univ := by
      rintro r ⟨I, hI, J, hJ, rfl⟩
      exact ⟨(I, J), trivial, rfl⟩
    have hfin := Set.finite_univ.image
      (fun p : Finset (Fin (Θ.p (k + 1))) × Finset (Fin (Θ.p k)) =>
            match p with | ⟨I, J⟩ => opNorm (subMat Θ k I J))
    exact hfin.subset hsub |>.bddAbove
  rcases Theta with ⟨D, q, V, c⟩
  rcases Theta1 with ⟨D1, q1, V1, c1⟩
  rcases Theta2 with ⟨D2, q2, V2, c2⟩
  have erow : q (D1 + 1) = q2 1 := hp2 1 (by omega) (by omega)
  have ecol : q D1 = q1 D1 := hp1 D1 le_rfl
  obtain ⟨I₀, hI₀⟩ := hne ⟨D, q, V, c⟩ (D1 + 1)
  obtain ⟨J₀, hJ₀⟩ := hne ⟨D, q, V, c⟩ D1
  refine csSup_le ⟨opNorm (subMat ⟨D, q, V, c⟩ D1 I₀ J₀), I₀, hI₀, J₀, hJ₀, rfl⟩ ?_
  rintro x ⟨I, hI, J, hJ, rfl⟩
  have hIfam : I.map (finCongr erow).toEmbedding ∈ admFamily ⟨D2, q2, V2, c2⟩ (0 + 1) := by
    have hD' : D = D1 + D2 := hD
    by_cases hDD : D1 = D
    · have hD2 : D2 = 0 := by omega
      have hIu : I = Finset.univ := by
        have h1 : I ∈ admFamily ⟨D, q, V, c⟩ (Nat.succ D1) := hI
        simpa [admFamily, hDD] using h1
      rw [hIu, Finset.map_univ_equiv (finCongr erow)]
      show Finset.univ ∈ (if (0 : ℕ) = D2 then
        ({Finset.univ} : Set (Finset (Fin (q2 (0 + 1))))) else admissible (V2 0) (c2 0))
      rw [if_pos hD2.symm]
      simp
    · have hD2 : ¬ ((0 : ℕ) = D2) := by omega
      have hIadm : I ∈ admissible (V D1) (c D1) := by
        have h1 : I ∈ admFamily ⟨D, q, V, c⟩ (Nat.succ D1) := hI
        simpa [admFamily, hDD] using h1
      show I.map (finCongr erow).toEmbedding ∈ (if (0 : ℕ) = D2 then
        ({Finset.univ} : Set (Finset (Fin (q2 (0 + 1))))) else admissible (V2 0) (c2 0))
      rw [if_neg hD2]
      intro i hi j hj hij
      obtain ⟨i₀, hi₀, hfi⟩ := Finset.mem_map.1 hi
      obtain ⟨j₀, hj₀, hfj⟩ := Finset.mem_map.1 hj
      have hfi2 : (finCongr erow) i₀ = i := hfi
      have hfj2 : (finCongr erow) j₀ = j := hfj
      have hij₀ : i₀ ≠ j₀ := by
        intro h
        exact hij (by rw [← hfi, ← hfj, h])
      intro hneg
      have hWn : V2 0 i = -(V2 0 j) := by simpa using congrArg Prod.fst hneg
      have hbn : c2 0 i = -(c2 0 j) := by simpa using congrArg Prod.snd hneg
      have hW2e : V D1 = (V2 0 * (V1 D1).submatrix (fun m => finCongr hc.symm m) id).submatrix
          (fun i => finCongr erow i) (fun j => finCongr ecol j) := hW2 erow ecol
      have hpt : ∀ (a : Fin (q (D1 + 1))) (y : Fin (q D1)),
          V D1 a y = ∑ m, V2 0 ((finCongr erow) a) m *
            (V1 D1) (finCongr hc.symm m) ((finCongr ecol) y) := by
        intro a y
        simp only [hW2e, Matrix.submatrix_apply, Matrix.mul_apply]
        rfl
      have hrow : V D1 i₀ = -(V D1 j₀) := by
        funext y
        show V D1 i₀ y = -((V D1 j₀) y)
        rw [hpt i₀ y, hpt j₀ y, hfi2, hfj2]
        rw [show (∑ m, V2 0 i m * ((V1 D1) (finCongr hc.symm m) ((finCongr ecol) y)))
              = ∑ m, -(V2 0 j m * ((V1 D1) (finCongr hc.symm m) ((finCongr ecol) y))) from
            Finset.sum_congr rfl (fun m _ => by
              rw [congrFun hWn m]
              show -(V2 0 j m) * ((V1 D1) (finCongr hc.symm m) ((finCongr ecol) y))
                = -(V2 0 j m * ((V1 D1) (finCongr hc.symm m) ((finCongr ecol) y)))
              ring)]
        simp
      have hb2e : c D1 = fun a => (V2 0 *ᵥ (fun m => c1 D1 (finCongr hc.symm m)) + c2 0)
          ((finCongr erow) a) := hb2 erow
      have hb1pt : c D1 i₀ =
          (V2 0 *ᵥ (fun m => c1 D1 (finCongr hc.symm m))) i + c2 0 i := by
        have h := congrFun hb2e i₀
        rw [hfi2] at h
        exact h
      have hb2pt : c D1 j₀ =
          (V2 0 *ᵥ (fun m => c1 D1 (finCongr hc.symm m))) j + c2 0 j := by
        have h := congrFun hb2e j₀
        rw [hfj2] at h
        exact h
      have hwsum : ∀ a : Fin (q2 1),
          (V2 0 *ᵥ (fun m => c1 D1 (finCongr hc.symm m))) a
            = ∑ m, V2 0 a m * c1 D1 (finCongr hc.symm m) := fun a => rfl
      have hwneg : (V2 0 *ᵥ (fun m => c1 D1 (finCongr hc.symm m))) i
          = -((V2 0 *ᵥ (fun m => c1 D1 (finCongr hc.symm m))) j) := by
        rw [hwsum i, hwsum j]
        rw [show (∑ m, V2 0 i m * c1 D1 (finCongr hc.symm m))
              = ∑ m, -(V2 0 j m * c1 D1 (finCongr hc.symm m)) from
            Finset.sum_congr rfl (fun m _ => by
              rw [congrFun hWn m]
              show -(V2 0 j m) * c1 D1 (finCongr hc.symm m)
                = -(V2 0 j m * c1 D1 (finCongr hc.symm m))
              ring)]
        simp
      have hbias : c D1 i₀ = -(c D1 j₀) := by
        rw [hb1pt, hb2pt, hwneg, hbn]
        ring
      exact hIadm i₀ hi₀ j₀ hj₀ hij₀ (by rw [hrow, hbias]; simp)
  have hJfam : J.map (finCongr ecol).toEmbedding ∈ admFamily ⟨D1, q1, V1, c1⟩ D1 := by
    cases D1 with
    | zero =>
        have hJu : J = Finset.univ := by simpa [admFamily] using hJ
        rw [hJu, Finset.map_univ_equiv (finCongr ecol)]
        simp [admFamily]
    | succ m =>
        have hD' : D = (m + 1) + D2 := hD
        have hp1' : ∀ k, k ≤ m + 1 → q k = q1 k := hp1
        have hW1' : ∀ k, k < m + 1 →
            ∀ (e1 : q (k + 1) = q1 (k + 1)) (e2 : q k = q1 k),
              V k = (V1 k).submatrix (finCongr e1) (finCongr e2) := hW1
        have hb1' : ∀ k, k < m + 1 → ∀ (e : q (k + 1) = q1 (k + 1)),
            c k = fun i => c1 k (finCongr e i) := hb1
        have hmD : ¬ (m = D) := by
          rw [hD']; omega
        rw [show admFamily ⟨D, q, V, c⟩ (Nat.succ m) = admissible (V m) (c m) from by
          simp [admFamily, hmD]] at hJ
        rw [show admFamily ⟨Nat.succ m, q1, V1, c1⟩ (Nat.succ m)
              = admissible (V1 m) (c1 m) from by simp [admFamily]]
        intro i hi j hj hij
        obtain ⟨i₀, hi₀, hfi⟩ := Finset.mem_map.1 hi
        obtain ⟨j₀, hj₀, hfj⟩ := Finset.mem_map.1 hj
        have hfi2 : (finCongr ecol) i₀ = i := hfi
        have hfj2 : (finCongr ecol) j₀ = j := hfj
        have hij₀ : i₀ ≠ j₀ := by
          intro h
          exact hij (by rw [← hfi, ← hfj, h])
        have e2 : q m = q1 m := hp1' m (by omega)
        have hW1m : V m = (V1 m).submatrix (fun x => finCongr ecol x) (fun y => finCongr e2 y) :=
          hW1' m (by omega) ecol e2
        have hb1m : c m = fun x => c1 m (finCongr ecol x) := hb1' m (by omega) ecol
        intro hneg
        have hWn : V1 m i = -(V1 m j) := by simpa using congrArg Prod.fst hneg
        have hbn : c1 m i = -(c1 m j) := by simpa using congrArg Prod.snd hneg
        have hrow : V m i₀ = -(V m j₀) := by
          funext y
          show V m i₀ y = -((V m j₀) y)
          have h1 : V m i₀ y = (V1 m) ((finCongr ecol) i₀) ((finCongr e2) y) := by
            rw [hW1m]; rfl
          have h2 : V m j₀ y = (V1 m) ((finCongr ecol) j₀) ((finCongr e2) y) := by
            rw [hW1m]; rfl
          rw [h1, h2, hfi2, hfj2]
          simpa using congrFun hWn ((finCongr e2) y)
        have hbias : c m i₀ = -(c m j₀) := by
          have ha : c m i₀ = c1 m i := by simpa [hb1m] using congrArg (c1 m) hfi
          have hb : c m j₀ = c1 m j := by simpa [hb1m] using congrArg (c1 m) hfj
          rw [ha, hb]
          exact hbn
        exact hJ i₀ hi₀ j₀ hj₀ hij₀ (by rw [hrow, hbias]; simp)
  have hop : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ),
      opNorm A = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := fun A => rfl
  have hopnn : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ),
      0 ≤ opNorm A := by
    intro m n _ _ _ A
    rw [hop A]
    positivity
  have hcomp : ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : F →L[ℝ] G) (g : E →L[ℝ] F), ‖f.comp g‖ ≤ ‖f‖ * ‖g‖ := by
    intro E F G _ _ _ _ _ _ f g
    refine ContinuousLinearMap.opNorm_le_bound (f.comp g) (by positivity) (fun x => ?_)
    rw [ContinuousLinearMap.comp_apply]
    calc ‖f (g x)‖ ≤ ‖f‖ * ‖g x‖ := ContinuousLinearMap.le_opNorm f (g x)
      _ ≤ ‖f‖ * (‖g‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm g x) (by positivity)
      _ = (‖f‖ * ‖g‖) * ‖x‖ := by ring
  have hlin : ∀ {m n l : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]
      (A : Matrix m n ℝ) (B : Matrix n l ℝ),
      Matrix.toEuclideanLin (A * B)
        = (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
    intro m n l _ _ _ _ A B
    refine LinearMap.ext fun x => ?_
    have h : ((Matrix.toEuclideanLin (A * B)) x).ofLp
        = (((Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B)) x).ofLp := by
      rw [Matrix.ofLp_toEuclideanLin_apply, LinearMap.comp_apply,
        Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec]
    have h2 := congrArg (WithLp.toLp 2) h
    simpa only [WithLp.toLp_ofLp] using h2
  have hclm : ∀ {m n l : Type} [Fintype m] [Fintype n] [DecidableEq n] [Fintype l]
      [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ),
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B))
        = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).comp
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) := by
    intro m n l _ _ _ _ _ A B
    rw [hlin]
    ext x
    rfl
  have hmul : ∀ {m n l : Type} [Fintype m] [Fintype n] [DecidableEq n] [Fintype l]
      [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ),
      opNorm (A * B) ≤ opNorm A * opNorm B := by
    intro m n l _ _ _ _ _ A B
    simp only [hop]
    rw [hclm A B]
    exact hcomp _ _
  have univEquiv : ∀ {α β : Type} [Fintype α] [DecidableEq α] (g : β ≃ α),
      { e : β ≃ ↑(Finset.univ : Finset α) // ∀ b, (e b).1 = g b } := by
    intro α β _ _ g
    exact ⟨⟨fun b => ⟨g b, Finset.mem_univ _⟩, fun y => g.symm y.1,
      fun b => g.symm_apply_apply b, fun y => Subtype.ext (g.apply_symm_apply y.1)⟩, fun b => rfl⟩
  have mapEquiv : ∀ {α β : Type} (s : Finset α) (f : α ↪ β),
      { e : ↑s ≃ ↑(s.map f) // ∀ x, (e x).1 = f x.1 } := by
    intro α β s f
    refine ⟨⟨fun x => ⟨f x.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩,
      fun y => ⟨(Finset.mem_map.1 y.2).choose, ((Finset.mem_map.1 y.2).choose_spec).1⟩, ?_, ?_⟩, ?_⟩
    · intro x
      apply Subtype.ext
      exact f.injective (((Finset.mem_map.1 (Finset.mem_map.2
        (⟨x.1, x.2, rfl⟩ : ∃ a ∈ s, f a = f x.1))).choose_spec).2)
    · intro y
      apply Subtype.ext
      exact ((Finset.mem_map.1 y.2).choose_spec).2
    · intro x
      rfl
  let A2 : Matrix ↑I (Fin (q2 0)) ℝ := fun i m => V2 0 ((finCongr erow) i.1) m
  let B2 : Matrix (Fin (q2 0)) ↑J ℝ :=
    fun m j => (V1 D1) (finCongr hc.symm m) ((finCongr ecol) j.1)
  have hsub : ∀ (i : ↑I) (j : ↑J), subMat ⟨D, q, V, c⟩ D1 I J i j = V D1 i.1 j.1 :=
    fun i j => rfl
  have hW2e : V D1 = (V2 0 * (V1 D1).submatrix (fun m => finCongr hc.symm m) id).submatrix
      (fun i => finCongr erow i) (fun j => finCongr ecol j) := hW2 erow ecol
  have hCIJ : ∀ (i : ↑I) (j : ↑J), subMat ⟨D, q, V, c⟩ D1 I J i j
      = ∑ m, V2 0 ((finCongr erow) i.1) m * (V1 D1) (finCongr hc.symm m) ((finCongr ecol) j.1) := by
    intro i j
    rw [hsub i j, hW2e, Matrix.submatrix_apply, Matrix.mul_apply]
    simp [Matrix.submatrix_apply]
  have hprod : subMat ⟨D, q, V, c⟩ D1 I J = A2 * B2 := by
    ext i j
    rw [hCIJ i j, Matrix.mul_apply]
  obtain ⟨φ, hφ⟩ := mapEquiv I (finCongr erow).toEmbedding
  obtain ⟨eu, heu⟩ := univEquiv (Equiv.refl (Fin (q2 0)))
  have hsub2 : ∀ (i : ↑(I.map (finCongr erow).toEmbedding))
      (j : ↑(Finset.univ : Finset (Fin (q2 0)))),
      subMat ⟨D2, q2, V2, c2⟩ 0 (I.map (finCongr erow).toEmbedding) Finset.univ i j = V2 0 i.1 j.1 :=
    fun i j => rfl
  have hA2mat : A2
      = (subMat ⟨D2, q2, V2, c2⟩ 0 (I.map (finCongr erow).toEmbedding) Finset.univ).submatrix
          (fun i => φ i) (fun m => eu m) := by
    ext i m
    rw [Matrix.submatrix_apply, hsub2 (φ i) (eu m), hφ i, heu m]
    simp
    rfl
  have hrew2 : opNorm A2
      = opNorm (subMat ⟨D2, q2, V2, c2⟩ 0 (I.map (finCongr erow).toEmbedding) Finset.univ) := by
    rw [hA2mat, statopia_math_node_3857191264_3a2117c2
      (subMat ⟨D2, q2, V2, c2⟩ 0 (I.map (finCongr erow).toEmbedding) Finset.univ) φ eu]
  have hle2' : opNorm (subMat ⟨D2, q2, V2, c2⟩ 0 (I.map (finCongr erow).toEmbedding) Finset.univ)
      ≤ ssnpFactor ⟨D2, q2, V2, c2⟩ 0 :=
    le_csSup (hbdd ⟨D2, q2, V2, c2⟩ 0)
      ⟨I.map (finCongr erow).toEmbedding, hIfam, Finset.univ, by simp [admFamily], rfl⟩
  have hle2 : opNorm A2 ≤ ssnpFactor ⟨D2, q2, V2, c2⟩ 0 := by
    rw [hrew2]
    exact hle2'
  obtain ⟨ψ, hψ⟩ := mapEquiv J (finCongr ecol).toEmbedding
  obtain ⟨e1c, he1c⟩ := univEquiv (finCongr hc.symm)
  have hsub1 : ∀ (i : ↑(Finset.univ : Finset (Fin (q1 (D1 + 1)))))
      (j : ↑(J.map (finCongr ecol).toEmbedding)),
      subMat ⟨D1, q1, V1, c1⟩ D1 Finset.univ (J.map (finCongr ecol).toEmbedding) i j
        = V1 D1 i.1 j.1 :=
    fun i j => rfl
  have hBmat : B2
      = (subMat ⟨D1, q1, V1, c1⟩ D1 Finset.univ (J.map (finCongr ecol).toEmbedding)).submatrix
          (fun m => e1c m) (fun j => ψ j) := by
    ext m j
    rw [Matrix.submatrix_apply, hsub1 (e1c m) (ψ j), he1c m, hψ j]
    simp
    rfl
  have hrewB : opNorm B2
      = opNorm (subMat ⟨D1, q1, V1, c1⟩ D1 Finset.univ (J.map (finCongr ecol).toEmbedding)) := by
    rw [hBmat, statopia_math_node_3857191264_3a2117c2
      (subMat ⟨D1, q1, V1, c1⟩ D1 Finset.univ (J.map (finCongr ecol).toEmbedding)) e1c ψ]
  have hrowfam : Finset.univ ∈ admFamily ⟨D1, q1, V1, c1⟩ (D1 + 1) := by
    simp [admFamily]
  have hleB' : opNorm (subMat ⟨D1, q1, V1, c1⟩ D1 Finset.univ (J.map (finCongr ecol).toEmbedding))
      ≤ ssnpFactor ⟨D1, q1, V1, c1⟩ D1 :=
    le_csSup (hbdd ⟨D1, q1, V1, c1⟩ D1)
      ⟨Finset.univ, hrowfam, J.map (finCongr ecol).toEmbedding, hJfam, rfl⟩
  have hleB : opNorm B2 ≤ ssnpFactor ⟨D1, q1, V1, c1⟩ D1 := by
    rw [hrewB]
    exact hleB'
  rw [hprod]
  have h1 : opNorm (A2 * B2) ≤ opNorm A2 * opNorm B2 := hmul A2 B2
  exact le_trans h1 (mul_le_mul hle2 hleB (hopnn _) (le_trans (hopnn _) hle2))
  /- @proof-region region.target-node.session.e9e0769b1283a789 end -/

end Statlib.Imported

