import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3151547171_294579a2 : ∀ (nrows ncols : ℕ) (W A : Matrix (Fin nrows) (Fin ncols) ℝ)
    (Irows Irows1 Irows2 : Finset (Finset (Fin nrows)))
    (Jcols Jcols1 Jcols2 : Finset (Finset (Fin ncols))),
    (opNormSpectral A ≤ ∑ i, ∑ j, |A i j|) ∧
    (BddAbove {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
      c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
        (fun j : ↥J => (j : Fin ncols)))}) ∧
    (ssnpNorm Irows (Finset.univ : Finset (Finset (Fin ncols))) W
      = ssnpNorm Irows {(Finset.univ : Finset (Fin ncols))} W) ∧
    (Jcols1 ⊆ Jcols2 → ssnpNorm Irows Jcols1 W ≤ ssnpNorm Irows Jcols2 W) ∧
    (Irows1 ⊆ Irows2 → ssnpNorm Irows1 Jcols W ≤ ssnpNorm Irows2 Jcols W) ∧
    (∀ gamma : ℝ, 0 < gamma →
      opNormSpectral (fun i j => gamma * A i j) = gamma * opNormSpectral A ∧
      ssnpNorm Irows Jcols (fun i j => gamma * W i j)
        = gamma * ssnpNorm Irows Jcols W) := by
  /- @proof-region region.target-node.session.6757a53c74416643 begin -/
  classical
  intro nrows ncols W A Irows Irows1 Irows2 Jcols Jcols1 Jcols2
  have hpt : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) (c : ℝ),
      c ∈ {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, M i j * x j) ^ 2)} →
      c ≤ ∑ i, ∑ j, |M i j| := by
    intro ι κ _ _ M c hc
    obtain ⟨x, hx1, rfl⟩ := hc
    have hMnn : (0:ℝ) ≤ ∑ i, ∑ j, |M i j| :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (M i j)))
    have hxj : ∀ j, |x j| ≤ 1 := by
      intro j
      have h1 : x j ^ 2 ≤ 1 := by
        rw [← hx1]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
      exact abs_le_of_sq_le_sq (by simpa using h1) zero_le_one
    have hrow : ∀ i, |∑ j, M i j * x j| ≤ ∑ j, |M i j| := by
      intro i
      calc |∑ j, M i j * x j| ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |M i j| * |x j| := by simp only [abs_mul]
        _ ≤ ∑ j, |M i j| * 1 :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hxj j) (abs_nonneg (M i j)))
        _ = ∑ j, |M i j| := by simp
    have hrow2 : ∀ i, (∑ j, M i j * x j) ^ 2 ≤ (∑ j, |M i j|) ^ 2 := by
      intro i
      rw [sq_le_sq]
      rw [abs_of_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg (M i j)))]
      exact hrow i
    have hstep1 : ∑ i, (∑ j, M i j * x j) ^ 2 ≤ ∑ i, (∑ j, |M i j|) ^ 2 :=
      Finset.sum_le_sum (fun i _ => hrow2 i)
    have hstep2 : ∑ i, (∑ j, |M i j|) ^ 2 ≤ (∑ i, ∑ j, |M i j|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (M i j)))
    have hS : ∑ i, (∑ j, M i j * x j) ^ 2 ≤ (∑ i, ∑ j, |M i j|) ^ 2 :=
      le_trans hstep1 hstep2
    rw [Real.sqrt_le_iff]
    exact ⟨hMnn, hS⟩
  have hBddOp : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, M i j * x j) ^ 2)} := by
    intro ι κ _ _ M
    exact ⟨_, fun c hc => hpt M c hc⟩
  have hopnn : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ),
      0 ≤ opNormSpectral M := by
    intro ι κ _ _ M
    rw [opNormSpectral]
    exact Real.sSup_nonneg (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := hc
      exact Real.sqrt_nonneg _)
  have hboundA : opNormSpectral A ≤ ∑ i, ∑ j, |A i j| := by
    rw [opNormSpectral]
    exact Real.sSup_le (fun c hc => hpt A c hc)
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (A i j))))
  have hBddI : ∀ (Ic : Finset (Finset (Fin nrows))) (Jc : Finset (Finset (Fin ncols))),
      BddAbove {c : ℝ | ∃ I ∈ Ic, ∃ J ∈ Jc,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥J => (j : Fin ncols)))} := by
    intro Ic Jc
    have hfin : ({c : ℝ | ∃ I ∈ Ic, ∃ J ∈ Jc,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥J => (j : Fin ncols)))}).Finite := by
      refine Set.Finite.subset
        (Finset.finite_toSet ((Ic ×ˢ Jc).image
          (fun p : Finset (Fin nrows) × Finset (Fin ncols) =>
            opNormSpectral (W.submatrix (fun i : ↥p.1 => (i : Fin nrows))
              (fun j : ↥p.2 => (j : Fin ncols)))))) ?_
      rintro c ⟨I, hI, J, hJ, rfl⟩
      rw [Finset.coe_image, Set.mem_image]
      refine ⟨(I, J), ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨hI, hJ⟩
    exact hfin.bddAbove
  refine ⟨hboundA, hBddI Irows Jcols, ?_, ?_, ?_, ?_⟩
  · have hcolmono : ∀ (I : Finset (Fin nrows)) (J₁ J₂ : Finset (Fin ncols)), J₁ ⊆ J₂ →
        opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J₁ => (j : Fin ncols))) ≤
        opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J₂ => (j : Fin ncols))) := by
      intro I J₁ J₂ hJ
      have hbridge : ∀ (K₁ K₂ : Finset (Fin ncols)), K₁ ⊆ K₂ → ∀ (f : Fin ncols → ℝ),
          (∀ a, a ∉ K₁ → f a = 0) →
          ∑ j : ↥K₂, f (j : Fin ncols) = ∑ j : ↥K₁, f (j : Fin ncols) := by
        intro K₁ K₂ hK f hz
        have e1 : ∑ j : ↥K₂, f (j : Fin ncols) = ∑ j ∈ K₂, f j := by
          rw [Finset.univ_eq_attach, Finset.sum_attach]
        have e2 : ∑ j ∈ K₂, f j = ∑ j ∈ K₁, f j :=
          (Finset.sum_subset hK (fun a _ ha => hz a ha)).symm
        have e3 : ∑ j ∈ K₁, f j = ∑ j : ↥K₁, f (j : Fin ncols) := by
          rw [Finset.univ_eq_attach, Finset.sum_attach]
        exact e1.trans (e2.trans e3)
      refine Real.sSup_le ?_ (hopnn _)
      rintro c ⟨y, hy1, rfl⟩
      set Y : Fin ncols → ℝ := fun a => if ha : a ∈ J₁ then y ⟨a, ha⟩ else 0 with hY
      have hYval : ∀ j : ↥J₁, Y (j : Fin ncols) = y j := by
        intro j
        simp only [hY]
        split_ifs with h
        · rfl
        · exact absurd j.2 h
      have hYzero : ∀ a, a ∉ J₁ → Y a = 0 := by
        intro a ha
        simp [hY, ha]
      have hA : ∑ j : ↥J₂, (Y (j : Fin ncols)) ^ 2 = 1 := by
        rw [hbridge J₁ J₂ hJ (fun a => Y a ^ 2) (fun a ha => by
          show Y a ^ 2 = 0
          rw [hYzero a ha]
          ring)]
        rw [show ∑ j : ↥J₁, (Y (j : Fin ncols)) ^ 2 = ∑ j : ↥J₁, (y j) ^ 2 from
          Finset.sum_congr rfl (fun j _ => by rw [hYval j])]
        exact hy1
      have hB : ∀ i : ↥I, ∑ j : ↥J₂, W (i : Fin nrows) (j : Fin ncols) * Y (j : Fin ncols)
          = ∑ j : ↥J₁, W (i : Fin nrows) (j : Fin ncols) * y j := by
        intro i
        rw [hbridge J₁ J₂ hJ (fun a => W (i : Fin nrows) a * Y a) (fun a ha => by
          show W (i : Fin nrows) a * Y a = 0
          rw [hYzero a ha]
          ring)]
        exact Finset.sum_congr rfl (fun j _ => by rw [hYval j])
      have hval : Real.sqrt (∑ i : ↥I, (∑ j : ↥J₁,
            (W.submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J₁ => (j : Fin ncols))) i j
              * y j) ^ 2)
          = Real.sqrt (∑ i : ↥I,
              (∑ j : ↥J₂, W (i : Fin nrows) (j : Fin ncols) * Y (j : Fin ncols)) ^ 2) := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        congr 1
        rw [hB i]
        exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.submatrix_apply])
      have hmem : Real.sqrt (∑ i : ↥I,
            (∑ j : ↥J₂, W (i : Fin nrows) (j : Fin ncols) * Y (j : Fin ncols)) ^ 2)
          ∈ {c : ℝ | ∃ x : ↥J₂ → ℝ, (∑ j, x j ^ 2) = 1 ∧
            c = Real.sqrt (∑ i, (∑ j, (W.submatrix (fun i : ↥I => (i : Fin nrows))
              (fun j : ↥J₂ => (j : Fin ncols))) i j * x j) ^ 2)} :=
        ⟨fun j => Y (j : Fin ncols), hA, by
          simp only [Matrix.submatrix_apply]⟩
      rw [opNormSpectral, hval]
      exact le_csSup (hBddOp _) hmem
    rw [ssnpNorm, ssnpNorm]
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ ?_
      · rintro c ⟨I, hI, J, hJ, rfl⟩
        exact le_trans (hcolmono I J Finset.univ (fun x _ => Finset.mem_univ x))
          (le_csSup (hBddI Irows {Finset.univ})
            ⟨I, hI, Finset.univ, Finset.mem_singleton.mpr rfl, rfl⟩)
      · exact Real.sSup_nonneg (by
          rintro c ⟨I, hI, J, hJ, rfl⟩
          exact hopnn _)
    · refine Real.sSup_le ?_ ?_
      · rintro c ⟨I, hI, J, hJ, rfl⟩
        have hJu : J = Finset.univ := Finset.mem_singleton.mp hJ
        rw [hJu]
        exact le_csSup (hBddI Irows Finset.univ)
          ⟨I, hI, Finset.univ, Finset.mem_univ _, rfl⟩
      · exact Real.sSup_nonneg (by
          rintro c ⟨I, hI, J, hJ, rfl⟩
          exact hopnn _)
  · intro hsub
    rw [ssnpNorm, ssnpNorm]
    refine Real.sSup_le ?_ ?_
    · rintro c ⟨I, hI, J, hJ, rfl⟩
      exact le_csSup (hBddI Irows Jcols2) ⟨I, hI, J, hsub hJ, rfl⟩
    · exact Real.sSup_nonneg (by
        rintro c ⟨I, hI, J, hJ, rfl⟩
        exact hopnn _)
  · intro hsub
    rw [ssnpNorm, ssnpNorm]
    refine Real.sSup_le ?_ ?_
    · rintro c ⟨I, hI, J, hJ, rfl⟩
      exact le_csSup (hBddI Irows2 Jcols) ⟨I, hsub hI, J, hJ, rfl⟩
    · exact Real.sSup_nonneg (by
        rintro c ⟨I, hI, J, hJ, rfl⟩
        exact hopnn _)
  · intro gamma hgamma
    have hscale : ∀ (S : Set ℝ) (a : ℝ), 0 < a → (∀ x ∈ S, 0 ≤ x) → BddAbove S →
        sSup ((fun c => a * c) '' S) = a * sSup S := by
      intro S a ha hnn hbdd
      have ha0 : a ≠ 0 := ne_of_gt ha
      have himgbdd : BddAbove ((fun c => a * c) '' S) := by
        obtain ⟨K, hK⟩ := hbdd
        exact ⟨a * K, by
          rintro y ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (hK hx) (le_of_lt ha)⟩
      refine le_antisymm ?_ ?_
      · refine Real.sSup_le ?_ (mul_nonneg (le_of_lt ha) (Real.sSup_nonneg hnn))
        rintro y ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) (le_of_lt ha)
      · have key : sSup S ≤ (1 / a) * sSup ((fun c => a * c) '' S) := by
          refine Real.sSup_le ?_ (mul_nonneg (by positivity) (Real.sSup_nonneg (by
            rintro y ⟨x, hx, rfl⟩
            exact mul_nonneg (le_of_lt ha) (hnn x hx))))
          intro x hx
          have h1 : a * x ≤ sSup ((fun c => a * c) '' S) := le_csSup himgbdd ⟨x, hx, rfl⟩
          calc x = (1 / a) * (a * x) := by field_simp
            _ ≤ (1 / a) * sSup ((fun c => a * c) '' S) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        calc a * sSup S ≤ a * ((1 / a) * sSup ((fun c => a * c) '' S)) :=
              mul_le_mul_of_nonneg_left key (le_of_lt ha)
          _ = sSup ((fun c => a * c) '' S) := by field_simp
    have hop_scale_gen : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) (a : ℝ),
        0 < a → opNormSpectral (fun i => fun j => a * M i j) = a * opNormSpectral M := by
      intro ι κ _ _ M a ha
      have hident : ∀ x : κ → ℝ,
          Real.sqrt (∑ i, (∑ j, (fun i => fun j => a * M i j) i j * x j) ^ 2)
            = a * Real.sqrt (∑ i, (∑ j, M i j * x j) ^ 2) := by
        intro x
        have hrow : ∀ i, ∑ j, (fun i => fun j => a * M i j) i j * x j
            = a * ∑ j, M i j * x j := by
          intro i
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        have htot : ∑ i, (∑ j, (fun i => fun j => a * M i j) i j * x j) ^ 2
            = a ^ 2 * ∑ i, (∑ j, M i j * x j) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [hrow i]; ring)
        rw [htot, Real.sqrt_mul (by positivity : (0:ℝ) ≤ a ^ 2), Real.sqrt_sq_eq_abs,
          abs_of_nonneg (le_of_lt ha)]
      have hset : {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
          c = Real.sqrt (∑ i, (∑ j, (fun i => fun j => a * M i j) i j * x j) ^ 2)}
          = (fun c => a * c) '' {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
            c = Real.sqrt (∑ i, (∑ j, M i j * x j) ^ 2)} := by
        ext c
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, ⟨x, hx, rfl⟩, (hident x).symm⟩
        · rintro ⟨d, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, (hident x).symm⟩
      rw [opNormSpectral, opNormSpectral, hset]
      exact hscale _ a ha (fun c hc => by
        obtain ⟨x, hx, rfl⟩ := hc
        exact Real.sqrt_nonneg _) (hBddOp M)
    constructor
    · exact hop_scale_gen A gamma hgamma
    · have hset2 : {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
          c = opNormSpectral (Matrix.submatrix (fun i : Fin nrows => fun j : Fin ncols => gamma * W i j)
            (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)))}
          = (fun c => gamma * c) '' {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
            c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
              (fun j : ↥J => (j : Fin ncols)))} := by
        ext c
        constructor
        · rintro ⟨I, hI, J, hJ, rfl⟩
          refine ⟨opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
            (fun j : ↥J => (j : Fin ncols))), ⟨I, hI, J, hJ, rfl⟩, ?_⟩
          simpa using (hop_scale_gen (W.submatrix (fun i : ↥I => (i : Fin nrows))
            (fun j : ↥J => (j : Fin ncols))) gamma hgamma).symm
        · rintro ⟨d, ⟨I, hI, J, hJ, rfl⟩, rfl⟩
          refine ⟨I, hI, J, hJ, ?_⟩
          simpa using (hop_scale_gen (W.submatrix (fun i : ↥I => (i : Fin nrows))
            (fun j : ↥J => (j : Fin ncols))) gamma hgamma).symm
      rw [ssnpNorm, ssnpNorm, hset2]
      exact hscale _ gamma hgamma (fun c hc => by
        obtain ⟨I, hI, J, hJ, rfl⟩ := hc
        exact hopnn _) (hBddI Irows Jcols)
  /- @proof-region region.target-node.session.6757a53c74416643 end -/

end Statlib.Imported

