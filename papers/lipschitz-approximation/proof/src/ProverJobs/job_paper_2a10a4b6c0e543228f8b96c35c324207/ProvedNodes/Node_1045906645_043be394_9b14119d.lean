import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1045906645_043be394 : ∀ (d D : ℕ) (q p : ℕ → ℕ)
    (hq0 : q 0 = d) (hql : q (D + 1) = 1)
    (hqpos : ∀ n : ℕ, n ≤ D + 1 → 0 < q n)
    (h0 : p 0 = d) (hout : p (D + 1) = 1)
    (hpq : ∀ n : ℕ, n ≤ D + 1 → p n ≤ q n)
    (Theta : SSNP.Representation D p)
    (l : ℕ) (hl : l ≤ D),
    LNN.FNNRep.ssnpLayer
      ({ p := q
         hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
         hp_zero := hq0
         hp_last := hql
         W := fun (n : ℕ) (i : Fin (q (n + 1))) (j : Fin (q n)) =>
           if hn : n < D + 1 then
             (if hi : (i : ℕ) < p (n + 1) then
               (if hj : (j : ℕ) < p n then
                 Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩
               else 0)
             else 0)
           else 0
         b := fun (n : ℕ) (i : Fin (q (n + 1))) =>
           if hn : n < D + 1 then
             (if hi : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ else 0)
           else 0 } : LNN.FNNRep d D) l
      ≤ SSNP.ssnp Theta ⟨l, Nat.lt_succ_of_le hl⟩ := by
  /- @proof-region region.target-node.session.2511d49f00ca2371 begin -/
  intro d D q p hq0 hql hqpos h0 hout hpq Theta l hl
  classical
  set N : LNN.FNNRep d D :=
    ({ p := q
       hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
       hp_zero := hq0
       hp_last := hql
       W := fun (n : ℕ) (i : Fin (q (n + 1))) (j : Fin (q n)) =>
         if hn : n < D + 1 then
           (if hi : (i : ℕ) < p (n + 1) then
             (if hj : (j : ℕ) < p n then
               Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩
             else 0)
           else 0)
         else 0
       b := fun (n : ℕ) (i : Fin (q (n + 1))) =>
         if hn : n < D + 1 then
           (if hi : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ else 0)
         else 0 } : LNN.FNNRep d D) with hN
  unfold LNN.FNNRep.ssnpLayer SSNP.ssnp
  apply Real.sSup_le
  · rintro c ⟨I, hI, J, hJ, rfl⟩
    unfold subOpNorm
    apply Real.sSup_le
    · rintro v ⟨x, hx, rfl⟩
      have hWval : ∀ (n : ℕ) (hn : n < D + 1) (i : Fin (q (n + 1))) (j : Fin (q n)),
          N.W n i j = if hi : (i : ℕ) < p (n + 1) then
            (if hj : (j : ℕ) < p n then Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0)
            else 0 := by
        intro n hn i j
        show (if hn' : n < D + 1 then
            (if hi : (i : ℕ) < p (n + 1) then
              (if hj : (j : ℕ) < p n then Theta.W ⟨n, hn'⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0)
              else 0) else 0) = _
        rw [dif_pos hn]
      have hWi : ∀ (i : Fin (q (l + 1))), ¬ ((i : ℕ) < p (l + 1)) → ∀ j : Fin (q l), N.W l i j = 0 := by
        intro i hi j
        rw [hWval l (Nat.lt_succ_of_le hl) i j, dif_neg hi]
      have hWgen : ∀ (i : Fin (q (l + 1))) (hi : (i : ℕ) < p (l + 1)) (j : Fin (q l))
          (hj : (j : ℕ) < p l),
          N.W l i j = Theta.W ⟨l, Nat.lt_succ_of_le hl⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ := by
        intro i hi j hj
        rw [hWval l (Nat.lt_succ_of_le hl) i j, dif_pos hi, dif_pos hj]
      have hWj : ∀ (i : Fin (q (l + 1))) (j : Fin (q l)), ¬ ((j : ℕ) < p l) → N.W l i j = 0 := by
        intro i j hj
        rw [hWval l (Nat.lt_succ_of_le hl) i j]
        by_cases hi : (i : ℕ) < p (l + 1)
        · rw [dif_pos hi]
          exact dif_neg hj
        · rw [dif_neg hi]
      have hcore2 : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
          (J : Finset (Fin n)) (y : Fin n → ℝ),
          (∑ j ∈ J, (y j) ^ 2) ≤ 1 → (∀ j, j ∉ J → y j = 0) →
          Real.sqrt (∑ i ∈ I, (A.mulVec y i) ^ 2) ≤ HighDim.MatrixAnalysis.opNorm A := by
        intro m n A I J y hy hy0
        have hfull : (∑ j : Fin n, (y j) ^ 2) ≤ 1 := by
          have h := Finset.sum_sdiff (s₁ := J) (fun x _ => Finset.mem_univ x)
            (f := fun j : Fin n => (y j) ^ 2)
          have hz : (∑ j ∈ (Finset.univ : Finset (Fin n)) \ J, (y j) ^ 2) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [hy0 j (Finset.mem_sdiff.mp hj).2]
            ring
          rw [hz, zero_add] at h
          rw [← h]
          exact hy
        have hY : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
          rw [EuclideanSpace.norm_eq]
          have h1 : (∑ i, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)).ofLp i‖ ^ 2)
              = ∑ j : Fin n, (y j) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
          rw [h1]
          calc Real.sqrt (∑ j : Fin n, (y j) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hfull
            _ = 1 := Real.sqrt_one
        have happ : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
            (WithLp.toLp 2 y) = (WithLp.toLp 2 (A.mulVec y) : EuclideanSpace ℝ (Fin m)) := by
          show (Matrix.toEuclideanLin A) (WithLp.toLp 2 y) = _
          rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
        have hnorm : ‖(WithLp.toLp 2 (A.mulVec y) : EuclideanSpace ℝ (Fin m))‖
            = Real.sqrt (∑ i : Fin m, (A.mulVec y i) ^ 2) := by
          rw [EuclideanSpace.norm_eq]
          congr 1
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        have hsub : (∑ i ∈ I, (A.mulVec y i) ^ 2)
            ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), (A.mulVec y i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => Finset.mem_univ x)
            (fun i _ _ => by positivity)
        refine le_trans (Real.sqrt_le_sqrt hsub) ?_
        unfold HighDim.MatrixAnalysis.opNorm
        rw [← hnorm, ← happ]
        calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) (WithLp.toLp 2 y)‖
            ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ *
                ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ * 1 := by
              exact mul_le_mul_of_nonneg_left hY (norm_nonneg _)
          _ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := mul_one _
      obtain ⟨hx1, hx0⟩ := hx
      have hpq1 : p (l + 1) ≤ q (l + 1) := hpq (l + 1) (Nat.succ_le_succ hl)
      have hpq0 : p l ≤ q l := hpq l (Nat.le_succ_of_le hl)
      set φi : Fin (p (l + 1)) → Fin (q (l + 1)) :=
        fun i => ⟨(i : ℕ), lt_of_lt_of_le i.isLt hpq1⟩ with hφi
      set φj : Fin (p l) → Fin (q l) :=
        fun j => ⟨(j : ℕ), lt_of_lt_of_le j.isLt hpq0⟩ with hφj
      set I' : Finset (Fin (p (l + 1))) := Finset.univ.filter (fun i => φi i ∈ I) with hI'
      set J' : Finset (Fin (p l)) := Finset.univ.filter (fun j => φj j ∈ J) with hJ'
      set x' : Fin (p l) → ℝ := fun j => x (φj j) with hx'
      have hmv_pad : ∀ (i : Fin (q (l + 1))), ¬ ((i : ℕ) < p (l + 1)) →
          (N.W l).mulVec x i = 0 := by
        intro i hi
        simp [Matrix.mulVec, hWi i hi]
      have hBval : ∀ (n : ℕ) (hn : n < D + 1) (i : Fin (q (n + 1))),
          ¬ ((i : ℕ) < p (n + 1)) → N.b n i = 0 := by
        intro n hn i hi
        show (if hn' : n < D + 1 then
            (if hi' : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn'⟩ ⟨(i : ℕ), hi'⟩ else 0)
            else 0) = 0
        rw [dif_pos hn, dif_neg hi]
      have hBgen : ∀ (n : ℕ) (hn : n < D + 1) (i : Fin (q (n + 1)))
          (hi : (i : ℕ) < p (n + 1)),
          N.b n i = Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ := by
        intro n hn i hi
        show (if hn' : n < D + 1 then
            (if hi' : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn'⟩ ⟨(i : ℕ), hi'⟩ else 0)
            else 0) = _
        rw [dif_pos hn, dif_pos hi]
      have hdrop : ∀ {α : Type} [DecidableEq α] (s t : Finset α) (g : α → ℝ),
          t ⊆ s → (∀ i ∈ s, i ∉ t → g i = 0) → ∑ i ∈ s, g i = ∑ i ∈ t, g i := by
        intro α _ s t g hts hzero
        have h := Finset.sum_sdiff hts (f := g)
        have hz : (∑ i ∈ s \ t, g i) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro i hi
          exact hzero i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
        rw [hz, zero_add] at h
        exact h.symm
      have hmap_univ : ∀ {α : Type} [LinearOrder α] [DecidableEq α] (s : Finset α),
          Finset.univ.image (s.orderEmbOfFin rfl) = s := by
        intro α _ _ s
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.orderEmbOfFin_mem s rfl a
        · have hc : (Finset.univ.image (s.orderEmbOfFin rfl)).card = s.card := by
            rw [Finset.card_image_of_injOn ?_, Finset.card_univ, Fintype.card_fin]
            intro a _ b _ hab
            exact (s.orderEmbOfFin rfl).injective hab
          exact le_of_eq hc.symm
      have hsum_enum : ∀ {α : Type} [LinearOrder α] [DecidableEq α] (s : Finset α) (g : α → ℝ),
          ∑ k : Fin s.card, g (s.orderEmbOfFin rfl k) = ∑ i ∈ s, g i := by
        intro α _ _ s g
        have h := Finset.sum_image (s := Finset.univ) (g := s.orderEmbOfFin rfl) (f := g)
          (fun a _ b _ hab => (s.orderEmbOfFin rfl).injective hab)
        rw [hmap_univ s] at h
        exact h.symm
      have hadmiss : ∀ (n : ℕ) (hn : n < D + 1) (I₀ : Finset (Fin (q (n + 1))))
          (hI₀ : I₀ ∈ admissibleRows (N.W n) (N.b n)),
          (Finset.univ.filter (fun i : Fin (p (n + 1)) =>
            (⟨(i : ℕ), lt_of_lt_of_le i.isLt
              (hpq (n + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ hn)))⟩ :
              Fin (q (n + 1))) ∈ I₀)) ∈ SSNP.Iadmiss (Theta.W ⟨n, hn⟩) (Theta.b ⟨n, hn⟩) := by
        intro n hn I₀ hI₀
        have hpred : ∀ a ∈ I₀, ∀ b ∈ I₀, a ≠ b →
            (N.W n a, N.b n a) ≠ -(N.W n b, N.b n b) := by
          have h := hI₀
          unfold admissibleRows at h
          rw [Finset.mem_filter] at h
          exact h.2
        have hrowgen : ∀ (i : Fin (p (n + 1))) (d : Fin (q n)) (hd : (d : ℕ) < p n),
            N.W n ⟨(i : ℕ), lt_of_lt_of_le i.isLt
                (hpq (n + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ hn)))⟩ d
              = Theta.W ⟨n, hn⟩ i ⟨(d : ℕ), hd⟩ := by
          intro i d hd
          rw [hWval n hn _ d, dif_pos i.isLt, dif_pos hd]
        have hrowpad : ∀ (i : Fin (p (n + 1))) (d : Fin (q n)), ¬ ((d : ℕ) < p n) →
            N.W n ⟨(i : ℕ), lt_of_lt_of_le i.isLt
                (hpq (n + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ hn)))⟩ d = 0 := by
          intro i d hd
          rw [hWval n hn _ d, dif_pos i.isLt]
          exact dif_neg hd
        unfold SSNP.Iadmiss
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · simp
        · intro i hi j hj hij hcon
          rw [Finset.mem_filter] at hi hj
          refine hpred _ hi.2 _ hj.2 (fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq))) ?_
          refine Prod.ext ?_ ?_
          · funext d
            show N.W n ⟨(i : ℕ), lt_of_lt_of_le i.isLt
                  (hpq (n + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ hn)))⟩ d
                = -(N.W n ⟨(j : ℕ), lt_of_lt_of_le j.isLt
                  (hpq (n + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ hn)))⟩ d)
            by_cases hd : (d : ℕ) < p n
            · rw [hrowgen i d hd, hrowgen j d hd]
              have hW := congrArg (fun q : (Fin (p n) → ℝ) × ℝ => q.1 ⟨(d : ℕ), hd⟩) hcon
              simpa using hW
            · rw [hrowpad i d hd, hrowpad j d hd]
              simp
          · have hb := congrArg (fun q : (Fin (p n) → ℝ) × ℝ => q.2) hcon
            have h1 : N.b n ⟨(i : ℕ), lt_of_lt_of_le i.isLt
                (hpq (n + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ hn)))⟩
                = Theta.b ⟨n, hn⟩ i := hBgen n hn _ i.isLt
            have h2 : N.b n ⟨(j : ℕ), lt_of_lt_of_le j.isLt
                (hpq (n + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ hn)))⟩
                = Theta.b ⟨n, hn⟩ j := hBgen n hn _ j.isLt
            rw [h1, h2]
            simpa using hb
      have hIsucc : I' ∈ SSNP.Ifam Theta (Fin.succ ⟨l, Nat.lt_succ_of_le hl⟩) := by
        unfold SSNP.Ifam SSNP.IfamAux
        dsimp only
        show I' ∈ (if h : l = D then ({Finset.univ} : Finset (Finset (Fin (p (l + 1)))))
          else SSNP.Iadmiss (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
            (Theta.b ⟨l, Nat.lt_succ_of_le hl⟩))
        by_cases hD : l = D
        · rw [dif_pos hD, Finset.mem_singleton]
          have hIu : I = Finset.univ := by
            have h2 := hI
            simp [LNN.FNNRep.rowFamAbove, hD] at h2
            exact h2
          refine Finset.ext (fun x => ⟨fun _ => Finset.mem_univ x, fun _ => ?_⟩)
          rw [hI']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hIu]; exact Finset.mem_univ _⟩
        · rw [dif_neg hD]
          have hIadm : I ∈ admissibleRows (N.W l) (N.b l) := by
            have h2 := hI
            have hne : l + 1 ≠ D + 1 := fun hc => hD (Nat.succ_injective hc)
            simp only [LNN.FNNRep.rowFamAbove, if_neg hne] at h2
            exact h2
          exact hadmiss l (Nat.lt_succ_of_le hl) I hIadm
      have hJcast : J' ∈ SSNP.Ifam Theta (Fin.castSucc ⟨l, Nat.lt_succ_of_le hl⟩) := by
        by_cases h0 : l = 0
        · subst h0
          have hJu : J = Finset.univ := by
            have h2 := hJ
            unfold LNN.FNNRep.rowFam at h2
            rw [dif_pos rfl] at h2
            simpa using h2
          have hJ'u : J' = Finset.univ := by
            refine Finset.ext (fun x => ⟨fun _ => Finset.mem_univ x, fun _ => ?_⟩)
            rw [hJ']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hJu]; exact Finset.mem_univ _⟩
          unfold SSNP.Ifam SSNP.IfamAux
          dsimp only
          show J' ∈ ({Finset.univ} : Finset (Finset (Fin (p 0))))
          rw [Finset.mem_singleton]
          exact hJ'u
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
          subst hk
          have hJadm : J ∈ admissibleRows (N.W k) (N.b k) := by
            have h2 := hJ
            unfold LNN.FNNRep.rowFam at h2
            rw [dif_neg (Nat.succ_ne_zero k)] at h2
            exact h2
          unfold SSNP.Ifam SSNP.IfamAux
          dsimp only
          show J' ∈ (if h : k = D then ({Finset.univ} : Finset (Finset (Fin (p (k + 1)))))
            else SSNP.Iadmiss (Theta.W ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_le hl)⟩)
              (Theta.b ⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_le hl)⟩))
          rw [dif_neg (Nat.ne_of_lt (Nat.lt_of_succ_le hl))]
          exact hadmiss k (Nat.lt_succ_of_lt (Nat.lt_of_succ_le hl)) J hJadm
      have hval : Real.sqrt (∑ i ∈ I, (N.W l).mulVec x i ^ 2)
          ≤ HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix
              ⇑(I'.orderEmbOfFin rfl) ⇑(J'.orderEmbOfFin rfl)) := by
        set Ig : Finset (Fin (q (l + 1))) := I.filter (fun k => (k : ℕ) < p (l + 1)) with hIg
        set Jg : Finset (Fin (q l)) := J.filter (fun k => (k : ℕ) < p l) with hJg
        have hdropI : (∑ i ∈ I, (N.W l).mulVec x i ^ 2)
            = ∑ i ∈ Ig, (N.W l).mulVec x i ^ 2 := by
          refine hdrop (s := I) (t := Ig) (g := fun i => (N.W l).mulVec x i ^ 2) ?_ ?_
          · intro k hk
            rw [hIg] at hk
            exact (Finset.mem_filter.mp hk).1
          · intro i hi hin
            have hpad : ¬ ((i : ℕ) < p (l + 1)) := fun hc => hin (by
              rw [hIg]
              exact Finset.mem_filter.mpr ⟨hi, hc⟩)
            show (N.W l).mulVec x i ^ 2 = 0
            rw [hmv_pad i hpad]
            ring
        have himgI : Ig = I'.image φi := by
          refine Finset.ext (fun i => ?_)
          rw [hIg]
          constructor
          · intro hmem
            obtain ⟨hiI, hig⟩ := Finset.mem_filter.mp hmem
            refine Finset.mem_image.mpr ⟨⟨(i : ℕ), hig⟩, ?_, ?_⟩
            · rw [hI']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [show φi ⟨(i : ℕ), hig⟩ = i from Fin.ext rfl]
                exact hiI⟩
            · exact Fin.ext rfl
          · intro hmem
            obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hmem
            rw [hI'] at hi'
            obtain ⟨-, hIφ⟩ := Finset.mem_filter.mp hi'
            exact Finset.mem_filter.mpr
              ⟨by rw [← heq]; exact hIφ, by rw [← heq]; exact i'.isLt⟩
        have himgJ : Jg = J'.image φj := by
          refine Finset.ext (fun j => ?_)
          rw [hJg]
          constructor
          · intro hmem
            obtain ⟨hjJ, hjg⟩ := Finset.mem_filter.mp hmem
            refine Finset.mem_image.mpr ⟨⟨(j : ℕ), hjg⟩, ?_, ?_⟩
            · rw [hJ']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [show φj ⟨(j : ℕ), hjg⟩ = j from Fin.ext rfl]
                exact hjJ⟩
            · exact Fin.ext rfl
          · intro hmem
            obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hmem
            rw [hJ'] at hj'
            obtain ⟨-, hJφ⟩ := Finset.mem_filter.mp hj'
            exact Finset.mem_filter.mpr
              ⟨by rw [← heq]; exact hJφ, by rw [← heq]; exact j'.isLt⟩
        have hsumI : (∑ i ∈ Ig, (N.W l).mulVec x i ^ 2)
            = ∑ i' ∈ I', (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).mulVec x' i' ^ 2 := by
          rw [himgI]
          refine (Finset.sum_image ?_).trans ?_
          · intro a _ b _ hab
            exact Fin.ext (by simpa using congrArg Fin.val hab)
          · refine Finset.sum_congr rfl ?_
            intro i' hi'
            have hmv1 : (N.W l).mulVec x (φi i')
                = ∑ j : Fin (q l), (N.W l) (φi i') j * x j := rfl
            have hmv2 : (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).mulVec x' i'
                = ∑ j' : Fin (p l), (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩) i' j' * x' j' := rfl
            have hdropJ : (∑ j : Fin (q l), (N.W l) (φi i') j * x j)
                = ∑ j ∈ J, (N.W l) (φi i') j * x j := by
              refine hdrop (s := (Finset.univ : Finset (Fin (q l)))) (t := J)
                (g := fun j => (N.W l) (φi i') j * x j)
                (fun k _ => Finset.mem_univ k) ?_
              intro j _ hj
              show (N.W l) (φi i') j * x j = 0
              rw [hx0 j hj, mul_zero]
            have hdropJg : (∑ j ∈ J, (N.W l) (φi i') j * x j)
                = ∑ j ∈ Jg, (N.W l) (φi i') j * x j := by
              refine hdrop (s := J) (t := Jg) (g := fun j => (N.W l) (φi i') j * x j) ?_ ?_
              · intro k hk
                rw [hJg] at hk
                exact (Finset.mem_filter.mp hk).1
              · intro j hj hjn
                have hpad : ¬ ((j : ℕ) < p l) := fun hc => hjn (by
                  rw [hJg]
                  exact Finset.mem_filter.mpr ⟨hj, hc⟩)
                show (N.W l) (φi i') j * x j = 0
                rw [hWj (φi i') j hpad, zero_mul]
            have himgJ' : (∑ j ∈ Jg, (N.W l) (φi i') j * x j)
                = ∑ j' ∈ J', (N.W l) (φi i') (φj j') * x (φj j') := by
              rw [himgJ]
              exact Finset.sum_image (fun a _ b _ hab =>
                Fin.ext (by simpa using congrArg Fin.val hab))
            have hgen : (∑ j' ∈ J', (N.W l) (φi i') (φj j') * x (φj j'))
                = ∑ j' ∈ J', (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩) i' j' * x' j' := by
              refine Finset.sum_congr rfl ?_
              intro j' _
              rw [hWgen (φi i') i'.isLt (φj j') j'.isLt]
            have hback : (∑ j' ∈ J', (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩) i' j' * x' j')
                = ∑ j' : Fin (p l), (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩) i' j' * x' j' := by
              refine (hdrop (s := (Finset.univ : Finset (Fin (p l)))) (t := J')
                (g := fun j' => (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩) i' j' * x' j')
                (fun k _ => Finset.mem_univ k) ?_).symm
              intro j' _ hj'
              have hnot : φj j' ∉ J := by
                intro hmem
                exact hj' (by rw [hJ']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
              show (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩) i' j' * x' j' = 0
              rw [show x' j' = 0 from hx0 (φj j') hnot, mul_zero]
            rw [hmv1, hmv2, hdropJ, hdropJg, himgJ', hgen, hback]
        have hJs : (∑ j' ∈ J', (x' j') ^ 2) ≤ 1 := by
          have h1 : (∑ j' ∈ J', (x' j') ^ 2) = ∑ j ∈ Jg, (x j) ^ 2 := by
            have hbridge : (∑ j' ∈ J', (x' j') ^ 2) = ∑ j ∈ J'.image φj, (x j) ^ 2 :=
              (Finset.sum_image (f := fun j => (x j) ^ 2)
                (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))).symm
            rw [hbridge, himgJ]
          rw [h1]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hx1
          · intro k hk
            rw [hJg] at hk
            exact (Finset.mem_filter.mp hk).1
          · intro k _ _
            positivity
        have hI'le : (∑ i' ∈ I', (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).mulVec x' i' ^ 2)
            = ∑ k : Fin I'.card,
                ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix ⇑(I'.orderEmbOfFin rfl)
                  ⇑(J'.orderEmbOfFin rfl)).mulVec
                  (fun k' => x' (⇑(J'.orderEmbOfFin rfl) k')) k ^ 2 := by
          have hbridge : (∑ i' ∈ I', (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).mulVec x' i' ^ 2)
              = ∑ k : Fin I'.card,
                  (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).mulVec x' (⇑(I'.orderEmbOfFin rfl) k) ^ 2 :=
            (hsum_enum I' (fun i' => (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).mulVec x' i' ^ 2)).symm
          rw [hbridge]
          refine Finset.sum_congr rfl ?_
          intro k _
          have hpt : (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).mulVec x' (⇑(I'.orderEmbOfFin rfl) k)
              = ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix ⇑(I'.orderEmbOfFin rfl)
                  ⇑(J'.orderEmbOfFin rfl)).mulVec
                  (fun k' => x' (⇑(J'.orderEmbOfFin rfl) k')) k := by
            have hL : (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).mulVec x' (⇑(I'.orderEmbOfFin rfl) k)
                = ∑ j' : Fin (p l), (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
                    (⇑(I'.orderEmbOfFin rfl) k) j' * x' j' := rfl
            have hR : ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix ⇑(I'.orderEmbOfFin rfl)
                  ⇑(J'.orderEmbOfFin rfl)).mulVec
                  (fun k' => x' (⇑(J'.orderEmbOfFin rfl) k')) k
                = ∑ k' : Fin J'.card, (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
                    (⇑(I'.orderEmbOfFin rfl) k) (⇑(J'.orderEmbOfFin rfl) k') *
                    x' (⇑(J'.orderEmbOfFin rfl) k') := rfl
            have hmid : (∑ k' : Fin J'.card, (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
                    (⇑(I'.orderEmbOfFin rfl) k) (⇑(J'.orderEmbOfFin rfl) k') *
                    x' (⇑(J'.orderEmbOfFin rfl) k'))
                = ∑ j' : Fin (p l), (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
                    (⇑(I'.orderEmbOfFin rfl) k) j' * x' j' := by
              have henum : (∑ k' : Fin J'.card, (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
                    (⇑(I'.orderEmbOfFin rfl) k) (⇑(J'.orderEmbOfFin rfl) k') *
                    x' (⇑(J'.orderEmbOfFin rfl) k'))
                  = ∑ j' ∈ J', (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
                    (⇑(I'.orderEmbOfFin rfl) k) j' * x' j' :=
                hsum_enum J' (fun j' => (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
                  (⇑(I'.orderEmbOfFin rfl) k) j' * x' j')
              rw [henum]
              exact (hdrop (s := (Finset.univ : Finset (Fin (p l)))) (t := J')
                (g := fun j' => (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩)
                  (⇑(I'.orderEmbOfFin rfl) k) j' * x' j')
                (fun a _ => Finset.mem_univ a)
                (fun j' _ hj' => by
                  have hnot : φj j' ∉ J := by
                    intro hmem
                    exact hj' (by rw [hJ']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
                  show (Theta.W ⟨l, Nat.lt_succ_of_le hl⟩) (⇑(I'.orderEmbOfFin rfl) k) j' *
                    x' j' = 0
                  rw [show x' j' = 0 from hx0 (φj j') hnot, mul_zero])).symm
            rw [hL, hR, hmid]
          exact congrArg (fun t => t ^ 2) hpt
        have hJs' : (∑ k' : Fin J'.card, (x' (⇑(J'.orderEmbOfFin rfl) k')) ^ 2) ≤ 1 := by
          have hbridge : (∑ k' : Fin J'.card, (x' (⇑(J'.orderEmbOfFin rfl) k')) ^ 2)
              = ∑ j' ∈ J', (x' j') ^ 2 := hsum_enum J' (fun j' => (x' j') ^ 2)
          rw [hbridge]
          exact hJs
        have hcore3 := hcore2 I'.card J'.card
          ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix ⇑(I'.orderEmbOfFin rfl)
            ⇑(J'.orderEmbOfFin rfl))
          (Finset.univ : Finset (Fin I'.card)) (Finset.univ : Finset (Fin J'.card))
          (fun k' => x' (⇑(J'.orderEmbOfFin rfl) k')) hJs'
          (fun k' hk => absurd (Finset.mem_univ k') hk)
        rw [hdropI, hsumI, hI'le]
        exact hcore3
      have hbdd : BddAbove {v : ℝ | ∃ I ∈ SSNP.Ifam Theta (Fin.succ ⟨l, Nat.lt_succ_of_le hl⟩),
          ∃ J ∈ SSNP.Ifam Theta (Fin.castSucc ⟨l, Nat.lt_succ_of_le hl⟩),
          v = HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix
              ⇑(I.orderEmbOfFin rfl) ⇑(J.orderEmbOfFin rfl))} := by
        refine ⟨∑ I ∈ SSNP.Ifam Theta (Fin.succ ⟨l, Nat.lt_succ_of_le hl⟩),
          ∑ J ∈ SSNP.Ifam Theta (Fin.castSucc ⟨l, Nat.lt_succ_of_le hl⟩),
            HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix
              ⇑(I.orderEmbOfFin rfl) ⇑(J.orderEmbOfFin rfl)), ?_⟩
        rintro v ⟨I, hI, J, hJ, rfl⟩
        have hnn : ∀ Jx ∈ SSNP.Ifam Theta (Fin.castSucc ⟨l, Nat.lt_succ_of_le hl⟩),
            0 ≤ HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix
              ⇑(I.orderEmbOfFin rfl) ⇑(Jx.orderEmbOfFin rfl)) := by
          intro Jx _
          unfold HighDim.MatrixAnalysis.opNorm
          exact norm_nonneg _
        have hnn2 : ∀ Ix ∈ SSNP.Ifam Theta (Fin.succ ⟨l, Nat.lt_succ_of_le hl⟩),
            0 ≤ ∑ Jx ∈ SSNP.Ifam Theta (Fin.castSucc ⟨l, Nat.lt_succ_of_le hl⟩),
              HighDim.MatrixAnalysis.opNorm ((Theta.W ⟨l, Nat.lt_succ_of_le hl⟩).submatrix
                ⇑(Ix.orderEmbOfFin rfl) ⇑(Jx.orderEmbOfFin rfl)) := by
          intro Ix _
          refine Finset.sum_nonneg ?_
          intro Jx _
          unfold HighDim.MatrixAnalysis.opNorm
          exact norm_nonneg _
        exact le_trans (Finset.single_le_sum hnn hJ) (Finset.single_le_sum hnn2 hI)
      refine le_trans hval ?_
      exact le_csSup hbdd ⟨I', hIsucc, J', hJcast, rfl⟩
    · apply Real.sSup_nonneg
      rintro v ⟨I', hI', J', hJ', rfl⟩
      unfold HighDim.MatrixAnalysis.opNorm
      exact norm_nonneg _
  · apply Real.sSup_nonneg
    rintro v ⟨I, hI, J, hJ, rfl⟩
    unfold HighDim.MatrixAnalysis.opNorm
    exact norm_nonneg _
  /- @proof-region region.target-node.session.2511d49f00ca2371 end -/

end

end Statlib.Imported

