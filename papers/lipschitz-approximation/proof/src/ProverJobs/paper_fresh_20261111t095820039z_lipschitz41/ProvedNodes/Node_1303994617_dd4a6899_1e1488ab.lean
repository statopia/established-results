import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1303994617_dd4a6899 : ∀ (m n : ℕ) (pFun : Fin m → ℕ)
    (A : (j : Fin m) → Matrix (Fin 1) (Fin (pFun j)) ℝ)
    (f : (Σ j : Fin m, Fin (pFun j)) ≃ Fin n)
    (M : Matrix (Fin 1) (Fin n) ℝ) (J : Finset (Fin n)) (B : ℝ)
    (hB : 0 ≤ B)
    (hM : ∀ (j : Fin m) (q : Fin (pFun j)), M 0 (f ⟨j, q⟩) = A j 0 q)
    (hA : ∀ j : Fin m,
      subOpNorm (A j) Finset.univ
        (Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J)) ≤ B),
    subOpNorm M Finset.univ J ≤ Real.sqrt (m : ℝ) * B := by
  /- @proof-region region.target-node.session.8e8d9163de420ffb begin -/
  intro m n pFun A f M J B hB hM hA
  classical
  have hrow : ∀ (k : ℕ) (W : Matrix (Fin 1) (Fin k) ℝ) (K : Finset (Fin k)),
      subOpNorm W Finset.univ K = Real.sqrt (∑ b ∈ K, (W 0 b) ^ 2) := by
    intro k W K
    haveI hss1 : Subsingleton (Fin 1) :=
      ⟨fun a b => Fin.ext (by rw [Nat.lt_one_iff.mp a.isLt, Nat.lt_one_iff.mp b.isLt])⟩
    set Msub : Matrix (↥(Finset.univ : Finset (Fin 1))) (↥K) ℝ :=
      W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1)) (fun j : ↥K => (j : Fin k))
      with hMsub
    have hsing : ∀ c : ℝ, (∑ _i : ↥(Finset.univ : Finset (Fin 1)), c) = c := by
      intro c
      have hcard : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 1))).card = 1 := by
        have hu : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 1)))
            = {⟨0, Finset.mem_univ 0⟩} := by
          ext a
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim a ⟨0, Finset.mem_univ 0⟩
        rw [hu, Finset.card_singleton]
      rw [Finset.sum_const, hcard]
      simp
    have key : ∀ (g : Fin k → ℝ), (∑ b : ↥K, g (b : Fin k)) = ∑ b ∈ K, g b := by
      intro g
      rw [Finset.univ_eq_attach K]
      exact Finset.sum_attach K g
    have hof : ∀ x : EuclideanSpace ℝ ↥K,
        ((Matrix.toEuclideanLin Msub) x).ofLp
          = fun _ : ↥(Finset.univ : Finset (Fin 1)) => ∑ b : ↥K, W 0 (b : Fin k) * x.ofLp b := by
      intro x
      rw [Matrix.ofLp_toEuclideanLin_apply]
      funext i
      simp only [Matrix.mulVec, dotProduct, hMsub, Matrix.submatrix, Matrix.of_apply]
      exact Finset.sum_congr rfl (fun b _ => by rw [Subsingleton.elim (i : Fin 1) 0])
    have hnormval : ∀ x : EuclideanSpace ℝ ↥K,
        ‖(Matrix.toEuclideanLin Msub) x‖ = |∑ b : ↥K, W 0 (b : Fin k) * x.ofLp b| := by
      intro x
      have hsum : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
            ‖((Matrix.toEuclideanLin Msub) x).ofLp i‖ ^ 2)
          = (∑ b : ↥K, W 0 (b : Fin k) * x.ofLp b) ^ 2 := by
        rw [hof x]
        rw [hsing (‖(∑ b : ↥K, W 0 (b : Fin k) * x.ofLp b)‖ ^ 2), Real.norm_eq_abs, sq_abs]
      calc ‖(Matrix.toEuclideanLin Msub) x‖
          = Real.sqrt (∑ i : ↥(Finset.univ : Finset (Fin 1)),
              ‖((Matrix.toEuclideanLin Msub) x).ofLp i‖ ^ 2) := by
            rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
        _ = Real.sqrt ((∑ b : ↥K, W 0 (b : Fin k) * x.ofLp b) ^ 2) := by rw [hsum]
        _ = |∑ b : ↥K, W 0 (b : Fin k) * x.ofLp b| := Real.sqrt_sq_eq_abs _
    have hle : ‖(Matrix.toEuclideanLin Msub).toContinuousLinearMap‖
        ≤ Real.sqrt (∑ b ∈ K, (W 0 b) ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
      show ‖(Matrix.toEuclideanLin Msub) x‖ ≤ Real.sqrt (∑ b ∈ K, (W 0 b) ^ 2) * ‖x‖
      have hWs : (∑ b : ↥K, |W 0 (b : Fin k)| ^ 2) = ∑ b ∈ K, (W 0 b) ^ 2 := by
        rw [key (fun a : Fin k => |W 0 a| ^ 2)]
        exact Finset.sum_congr rfl (fun b _ => by rw [sq_abs])
      have hxs : Real.sqrt (∑ b : ↥K, |x.ofLp b| ^ 2) = ‖x‖ := by
        have e : (∑ b : ↥K, |x.ofLp b| ^ 2) = ∑ b : ↥K, ‖x.ofLp b‖ ^ 2 :=
          Finset.sum_congr rfl (fun b _ => by rw [Real.norm_eq_abs])
        rw [e, ← EuclideanSpace.norm_sq_eq x, Real.sqrt_sq (norm_nonneg x)]
      calc ‖(Matrix.toEuclideanLin Msub) x‖ = |∑ b : ↥K, W 0 (b : Fin k) * x.ofLp b| := hnormval x
        _ ≤ ∑ b : ↥K, |W 0 (b : Fin k)| * |x.ofLp b| := by
            refine le_trans (Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset ↥K))
              (f := fun b : ↥K => W 0 (b : Fin k) * x.ofLp b)) (le_of_eq ?_)
            exact Finset.sum_congr rfl (fun b _ => abs_mul _ _)
        _ ≤ Real.sqrt (∑ b : ↥K, |W 0 (b : Fin k)| ^ 2)
              * Real.sqrt (∑ b : ↥K, |x.ofLp b| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = Real.sqrt (∑ b ∈ K, (W 0 b) ^ 2) * ‖x‖ := by rw [hWs, hxs]
    have hge : Real.sqrt (∑ b ∈ K, (W 0 b) ^ 2)
        ≤ ‖(Matrix.toEuclideanLin Msub).toContinuousLinearMap‖ := by
      have hWs : (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2) = ∑ b ∈ K, (W 0 b) ^ 2 :=
        key (fun a : Fin k => (W 0 a) ^ 2)
      have hSnn : (0:ℝ) ≤ ∑ b : ↥K, (W 0 (b : Fin k)) ^ 2 :=
        Finset.sum_nonneg (fun b _ => sq_nonneg _)
      have hx0norm : ‖(WithLp.toLp 2 (fun b : ↥K => W 0 (b : Fin k)) : EuclideanSpace ℝ ↥K)‖
          = Real.sqrt (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2) := by
        have e : (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2)
            = ‖(WithLp.toLp 2 (fun b : ↥K => W 0 (b : Fin k)) : EuclideanSpace ℝ ↥K)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        rw [e, Real.sqrt_sq (norm_nonneg _)]
      have hx0eval : ‖(Matrix.toEuclideanLin Msub)
            (WithLp.toLp 2 (fun b : ↥K => W 0 (b : Fin k)) : EuclideanSpace ℝ ↥K)‖
          = ∑ b : ↥K, (W 0 (b : Fin k)) ^ 2 := by
        rw [hnormval]
        rw [show (∑ b : ↥K, W 0 (b : Fin k) * W 0 (b : Fin k))
            = ∑ b : ↥K, (W 0 (b : Fin k)) ^ 2 from
          Finset.sum_congr rfl (fun b _ => by ring)]
        exact abs_of_nonneg hSnn
      have hop : ‖(Matrix.toEuclideanLin Msub)
            (WithLp.toLp 2 (fun b : ↥K => W 0 (b : Fin k)) : EuclideanSpace ℝ ↥K)‖
          ≤ ‖(Matrix.toEuclideanLin Msub).toContinuousLinearMap‖ *
            ‖(WithLp.toLp 2 (fun b : ↥K => W 0 (b : Fin k)) : EuclideanSpace ℝ ↥K)‖ :=
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin Msub).toContinuousLinearMap
          (WithLp.toLp 2 (fun b : ↥K => W 0 (b : Fin k)) : EuclideanSpace ℝ ↥K)
      have hkey : (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2)
          ≤ ‖(Matrix.toEuclideanLin Msub).toContinuousLinearMap‖ *
            Real.sqrt (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2) := by
        rw [← hx0norm, ← hx0eval]
        exact hop
      rw [← hWs]
      have hsq : Real.sqrt (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2)
            * Real.sqrt (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2)
          ≤ ‖(Matrix.toEuclideanLin Msub).toContinuousLinearMap‖ *
            Real.sqrt (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2) := by
        rw [Real.mul_self_sqrt hSnn]
        exact hkey
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ b : ↥K, (W 0 (b : Fin k)) ^ 2)) with h0 | hpos
      · rw [← h0]
        exact norm_nonneg _
      · exact le_of_mul_le_mul_right hsq hpos
    exact le_antisymm hle hge
  have hAsq : ∀ j : Fin m,
      ∑ q ∈ Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J), (A j 0 q) ^ 2 ≤ B ^ 2 := by
    intro j
    have h1 : subOpNorm (A j) Finset.univ
        (Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J))
        = Real.sqrt (∑ q ∈ Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J), (A j 0 q) ^ 2) :=
      hrow (pFun j) (A j) _
    have h2 : Real.sqrt (∑ q ∈ Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J), (A j 0 q) ^ 2) ≤ B := by
      rw [← h1]
      exact hA j
    have hS : (0:ℝ) ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J), (A j 0 q) ^ 2 :=
      Finset.sum_nonneg (fun q _ => sq_nonneg _)
    have h3 : Real.sqrt (∑ q ∈ Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J), (A j 0 q) ^ 2) ^ 2 ≤ B ^ 2 := by
      nlinarith [h2, hB, Real.sq_sqrt hS, Real.sqrt_nonneg (∑ q ∈ Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J), (A j 0 q) ^ 2)]
    rwa [Real.sq_sqrt hS] at h3
  have himage : (Finset.univ.filter (fun p : Σ j : Fin m, Fin (pFun j) => f p ∈ J)).image f = J := by
    ext a
    constructor
    · intro ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hp).2
    · intro ha
      refine Finset.mem_image.mpr ⟨f.symm a, ?_, f.apply_symm_apply a⟩
      simp [Finset.mem_filter, ha]
  have hMsum : ∑ a ∈ J, (M 0 a) ^ 2
      = ∑ p ∈ (Finset.univ.filter (fun p : Σ j : Fin m, Fin (pFun j) => f p ∈ J)), (M 0 (f p)) ^ 2 := by
    conv_lhs => rw [← himage]
    exact Finset.sum_image (fun x _ y _ h => f.injective h)
  have hJ : ∑ a ∈ J, (M 0 a) ^ 2
      = ∑ j : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J), (A j 0 q) ^ 2 := by
    rw [hMsum]
    have h2 : ∑ p ∈ (Finset.univ.filter (fun p : Σ j : Fin m, Fin (pFun j) => f p ∈ J)), (M 0 (f p)) ^ 2
        = ∑ p ∈ (Finset.univ.filter (fun p : Σ j : Fin m, Fin (pFun j) => f p ∈ J)), (A p.1 0 p.2) ^ 2 :=
      Finset.sum_congr rfl (fun p _ => by rw [hM p.1 p.2])
    rw [h2]
    have hsigma : (Finset.univ.filter (fun p : Σ j : Fin m, Fin (pFun j) => f p ∈ J))
        = Finset.univ.sigma (fun j : Fin m => Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J)) := by
      ext p
      simp [Finset.mem_filter, Finset.mem_sigma]
    rw [hsigma, Finset.sum_sigma]
  have hbound : ∑ a ∈ J, (M 0 a) ^ 2 ≤ (m : ℝ) * B ^ 2 := by
    rw [hJ]
    calc ∑ j : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin (pFun j) => f ⟨j, q⟩ ∈ J), (A j 0 q) ^ 2
        ≤ ∑ _j : Fin m, B ^ 2 := Finset.sum_le_sum (fun j _ => hAsq j)
      _ = (m : ℝ) * B ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hrow n M J]
  calc Real.sqrt (∑ a ∈ J, (M 0 a) ^ 2) ≤ Real.sqrt ((m : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hbound
    _ = Real.sqrt (m : ℝ) * B := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hB]
  /- @proof-region region.target-node.session.8e8d9163de420ffb end -/

end Statlib.Imported

