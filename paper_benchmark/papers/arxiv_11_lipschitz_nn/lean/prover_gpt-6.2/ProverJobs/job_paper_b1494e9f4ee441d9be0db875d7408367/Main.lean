import ProverJobs.job_paper_b1494e9f4ee441d9be0db875d7408367.ExternalNodes.Node_2145f16ea0c94609bfac
import ProverJobs.job_paper_b1494e9f4ee441d9be0db875d7408367.ExternalNodes.Node_454038ff037042409790
import ProverJobs.job_paper_b1494e9f4ee441d9be0db875d7408367.Vocabulary
import ProverJobs.job_paper_b1494e9f4ee441d9be0db875d7408367.ProvedNodes
import ProverJobs.job_paper_b1494e9f4ee441d9be0db875d7408367.Base

open scoped BigOperators
namespace Statlib.Imported
noncomputable section
open MultivariateReset

theorem paper_b1494e9f4ee441d9be0db875d7408367
    (d : ℕ) (hd : 2 ≤ d) (B : ℝ) (hB : 0 ≤ B)
    (alpha beta : Fin (d - 1) → ℝ) (hThreshold : ∀ k : Fin (d - 1), alpha k < beta k) :
    let R : Fin (d - 1) → ℝ := fun k => B / (beta k - alpha k)
    let Rstar : ℝ := Real.sqrt (∑ k : Fin (d - 1), (R k) ^ (2 : ℕ))
    ∃ Phi : (Fin d → ℝ) → (Fin d → ℝ),
      Phi ∈ SSNN d d 2 (2 * d + 1) (Real.sqrt (1 + Rstar ^ (2 : ℕ))) ∧
      ∀ (H : ℝ) (z : Fin (d - 1) → ℝ),
        H ∈ Set.Icc (0 : ℝ) B → (∀ k : Fin (d - 1), z k ∈ Set.Icc (0 : ℝ) 1) →
        let x : Fin d → ℝ := prepend hd H z
        let first : Fin d := ⟨0, by omega⟩
        Phi x = prepend hd (min H (∑ k : Fin (d - 1), R k * relu (beta k - z k))) z ∧
          ((∃ k : Fin (d - 1), z k ≤ alpha k) → Phi x first = H) ∧
          ((∀ k : Fin (d - 1), beta k ≤ z k) → Phi x first = 0)
:= by
  /- @proof-region region.root.1395e12191c1 begin -/
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  intro R Rstar
  let G := Real.sqrt (1 + Rstar ^ 2)
  let T (z : Fin m → ℝ) := ∑ k, R k * relu (beta k - z k)
  have hG : 0 < G := by dsimp [G]; positivity
  have hR (k : Fin m) : 0 ≤ R k :=
    div_nonneg hB (sub_pos.mpr (hThreshold k)).le
  have hGap (k : Fin m) : R k * (beta k - alpha k) = B :=
    div_mul_cancel₀ _ (sub_pos.mpr (hThreshold k)).ne'
  have hFirst (H : ℝ) (z : Fin m → ℝ) :
      prepend hd H z ⟨0, by omega⟩ = H := by simp [prepend, Fin.cast]
  suffices h : ∃ Phi ∈ SSNN (m + 1) (m + 1) 2 (2 * (m + 1) + 1) G,
      ∀ H z, H ∈ Set.Icc (0 : ℝ) B → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        Phi (prepend hd H z) = prepend hd (min H (T z)) z by
    obtain ⟨Phi, hPhi, hEval⟩ := h
    refine ⟨Phi, hPhi, ?_⟩
    intro H z hH hz
    dsimp only
    refine ⟨hEval H z hH hz, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      rw [hEval H z hH hz, hFirst, min_eq_left]
      calc
        H ≤ B := hH.2
        _ = R k * (beta k - alpha k) := (hGap k).symm
        _ ≤ R k * relu (beta k - z k) := by
          exact mul_le_mul_of_nonneg_left ((sub_le_sub_left hk _).trans (le_max_left _ _)) (hR k)
        _ ≤ T z := Finset.single_le_sum
          (fun j _ => mul_nonneg (hR j) (show 0 ≤ relu (beta j - z j) from le_max_right _ _))
          (Finset.mem_univ k)
    · intro hz'
      have ht : T z = 0 := by
        dsimp [T]
        simp [relu, max_eq_right (sub_nonpos.mpr (hz' _))]
      rw [hEval H z hH hz, hFirst, ht, min_eq_right hH.1]
  have hLayerNonneg {a b L : ℕ} (N : ReLUNet a b L) (k : Fin (L + 1)) :
      0 ≤ N.layerSSNP k := by
    unfold ReLUNet.layerSSNP
    apply Real.sSup_nonneg
    rintro x ⟨I, J, _, _, rfl⟩
    unfold ReLUNet.submatrixNorm
    split <;> positivity
  by_cases hr : 0 < Rstar
  · obtain ⟨F, hF, hFeval⟩ := scaled_hinge_block_9301c17a (m + 1) hd R beta hr
    obtain ⟨_, _, N1, hN1w, hN1s, rfl⟩ := hF
    obtain ⟨M, hM, hMeval⟩ :=
      PaperProofTasks.job_paper_277e2e5124774ab3a790ee818040d3fd.Statlib.Imported.paper_277e2e5124774ab3a790ee818040d3fd
        (-1) m (Or.inr rfl)
    obtain ⟨N2, hN2w, hN2s, rfl⟩ := hM
    let toSplit {a b L : ℕ} (N : ReLUNet a b L) :
        PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet a b L :=
      ⟨N.p, N.inputWidth, N.outputWidth, N.weight, N.bias⟩
    have hToEval {a b L : ℕ} (N : ReLUNet a b L) : (toSplit N).eval = N.eval := by
      have h (x : Fin a → ℝ) (k : ℕ) (hk : k ≤ L) :
          (toSplit N).hiddenEval x k hk = N.hiddenEval x k hk := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet.hiddenEval,
            ReLUNet.hiddenEval, ih]
          rfl
      funext x i
      rw [PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet.eval,
        ReLUNet.eval, h]
      rfl
    have hToNorm {a b L : ℕ} (N : ReLUNet a b L) : (toSplit N).ssnp = N.ssnp := by
      unfold PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet.ssnp ReLUNet.ssnp
      apply Finset.prod_congr rfl
      intro k _
      unfold PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet.layerSSNP ReLUNet.layerSSNP
      congr 1
      ext x
      refine exists_congr fun I => exists_congr fun J => ?_
      have ha (l : ℕ) (K : Finset (Fin (N.p l))) : (toSplit N).admissible l K ↔ N.admissible l K := by
        cases l <;> rfl
      rw [ha, ha]
      rfl
    let M2 : PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet (m + 2) (m + 1) 1 :=
      ⟨N2.p, N2.inputWidth, N2.outputWidth, N2.weight, N2.bias⟩
    have hM2s : M2.ssnp ≤ 1 := hN2s
    have hM2eval : M2.eval = N2.eval := by
      funext x i
      simp only [PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet.eval,
        PaperProofTasks.job_paper_277e2e5124774ab3a790ee818040d3fd.Statlib.Imported.MaxMin.ReLUNet.eval,
        PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet.hiddenEval,
        PaperProofTasks.job_paper_277e2e5124774ab3a790ee818040d3fd.Statlib.Imported.MaxMin.ReLUNet.hiddenEval]
      rfl
    obtain ⟨C, hCw, hCe, hCs⟩ :=
      PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.paper_1c0e161f0d3b4ecb8317fbd973045368.2.1
        (m + 1) (m + 2) (m + 1) 1 1 (2 * (m + 1) - 1) (m + 4) (toSplit N1) M2 hN1w hN2w
    have hFormula (H : ℝ) (z : Fin m → ℝ) (hh : 0 ≤ H) (hz : ∀ k, 0 ≤ z k) :
        C.eval (prepend hd H z) = prepend hd (min H (T z)) z := by
      rw [hCe, Function.comp_apply, hToEval, hM2eval, hFeval H z hh hz]
      have hf (v : ℝ) : prepend hd v z = Fin.cons (α := fun _ => ℝ) v z := by
        funext i
        congr 1
      rw [hf, hf]
      obtain ⟨he, _, hmin⟩ := hMeval H (T z) z hz
      change N2.eval (Fin.cons H (Fin.cons (T z) z)) = _
      have hscalar : (H + T z + (-1 : ℝ) * |H - T z|) / 2 = min H (T z) := by
        rw [he] at hmin
        simpa using hmin rfl
      rw [he, hscalar]
    have hCp (k : Fin 4) : 0 < C.p k.val := by
      by_contra! hk
      have hzero : C.p k.val = 0 := by omega
      have hk3 : k.val ≠ 3 := by
        intro he
        rw [he, C.outputWidth] at hzero
        omega
      have hle : k.val ≤ 2 := by omega
      let x : Fin (m + 1) → ℝ := prepend hd 0 (fun _ => 0)
      let y : Fin (m + 1) → ℝ := prepend hd 0 (fun _ => 1)
      have he (l : ℕ) (hl : l ≤ 2) (hkl : k.val ≤ l) :
          C.hiddenEval x l hl = C.hiddenEval y l hl := by
        induction l with
        | zero =>
          funext i
          have hi := i.isLt
          have hk0 : k.val = 0 := by omega
          rw [hk0] at hzero
          omega
        | succ l ih =>
          by_cases hkl' : k.val ≤ l
          · simp only [PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet.hiddenEval,
              ih (by omega) hkl']
          · funext i
            have hi := i.isLt
            have hk' : k.val = l + 1 := by omega
            rw [hk'] at hzero
            omega
      have heval : C.eval x = C.eval y := by
        funext i
        simp only [PaperProofTasks.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Statlib.Imported.MultivariateReset.ReLUNet.eval,
          he 2 le_rfl hle]
      have hout := (hFormula 0 (fun _ => 0) le_rfl (fun _ => le_rfl)).symm.trans
        (heval.trans (hFormula 0 (fun _ => 1) le_rfl (fun _ => zero_le_one)))
      let i : Fin m := ⟨0, by omega⟩
      have hi := congrFun hout i.succ
      have h01 : (0 : ℝ) = 1 := by
        change Fin.cons (α := fun _ => ℝ) _ (fun _ => 0) i.succ =
          Fin.cons (α := fun _ => ℝ) _ (fun _ => 1) i.succ at hi
        simpa only [Fin.cons_succ] using hi
      exact zero_ne_one h01
    let N : ReLUNet (m + 1) (m + 1) 2 :=
      ⟨C.p, C.inputWidth, C.outputWidth, hCp, C.weight, C.bias⟩
    have hback : toSplit N = C := by cases C; rfl
    have hNe : N.eval = C.eval := (hToEval N).symm.trans (congrArg (fun A => A.eval) hback)
    have hNs : N.ssnp = C.ssnp := (hToNorm N).symm.trans (congrArg (fun A => A.ssnp) hback)
    rw [hToNorm] at hCs
    refine ⟨N.eval, ⟨by decide, hG, N, ?_, ?_, rfl⟩, ?_⟩
    · intro k
      exact (hCw k).trans (by omega)
    · rw [hNs]
      calc
        C.ssnp ≤ M2.ssnp * N1.ssnp := hCs
        _ ≤ 1 * N1.ssnp := mul_le_mul_of_nonneg_right hM2s
          (Finset.prod_nonneg (fun k _ => hLayerNonneg N1 k))
        _ = N1.ssnp := one_mul _
        _ ≤ G := hN1s
    · intro H z hH hz
      rw [hNe]
      exact hFormula H z hH.1 (fun k => (hz k).1)
  · classical
    have hr0 : Rstar = 0 := le_antisymm (le_of_not_gt hr) (Real.sqrt_nonneg _)
    have hsum : (∑ k : Fin m, R k ^ 2) = 0 := by
      calc
        (∑ k : Fin m, R k ^ 2) = Rstar ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ = 0 := by rw [hr0]; norm_num
    have hR0 (k : Fin m) : R k = 0 := by
      have hk : R k ^ 2 ≤ ∑ j : Fin m, R j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (R j)) (Finset.mem_univ k)
      rw [hsum] at hk
      nlinarith [sq_nonneg (R k)]
    have hB0 : B = 0 := by
      let k : Fin m := ⟨0, by omega⟩
      simpa only [hR0 k, zero_mul] using (hGap k).symm
    have hG1 : G = 1 := by simp [G, hr0]
    let D := m + 1
    let N : ReLUNet D D 2 := {
      p := fun _ => D
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun _ => by dsimp [D]; omega
      weight := fun _ => 1
      bias := fun _ _ => 0 }
    have hSub (k : Fin 3) (I J : Finset (Fin D)) : N.submatrixNorm k I J ≤ 1 := by
      unfold ReLUNet.submatrixNorm
      split
      · exact zero_le_one
      · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro x
        rw [one_mul]
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simp only [EuclideanSpace.norm_sq_eq]
        let v (i : Fin D) : ℝ := if h : i ∈ J then x.ofLp ⟨i, h⟩ else 0
        have hv (i : {i : Fin D // i ∈ I}) :
            (Matrix.toEuclideanLin ((1 : Matrix (Fin D) (Fin D) ℝ).submatrix
              (fun i : {i : Fin D // i ∈ I} => i.val)
              (fun j : {j : Fin D // j ∈ J} => j.val)) x).ofLp i = v i.val := by
          rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
          change (∑ j : {j : Fin D // j ∈ J}, (1 : Matrix (Fin D) (Fin D) ℝ) i.val j.val * x.ofLp j) = _
          simp only [Matrix.one_apply]
          by_cases hi : i.val ∈ J
          · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : {j : Fin D // j ∈ J})]
            · simp [v, hi]
            · intro b _ hb
              have hab : i.val ≠ b.val := fun he => hb (Subtype.ext he.symm)
              simp [hab]
            · simp
          · rw [Finset.sum_eq_zero]
            · simp [v, hi]
            · intro j _
              have hij : i.val ≠ j.val := fun he => hi (he ▸ j.property)
              simp [hij]
        change (∑ i : {i : Fin D // i ∈ I}, ‖(Matrix.toEuclideanLin
          ((1 : Matrix (Fin D) (Fin D) ℝ).submatrix
            (fun i : {i : Fin D // i ∈ I} => i.val)
            (fun j : {j : Fin D // j ∈ J} => j.val)) x).ofLp i‖ ^ 2) ≤
          ∑ j : {j : Fin D // j ∈ J}, ‖x.ofLp j‖ ^ 2
        simp only [hv]
        calc
          (∑ i : {i : Fin D // i ∈ I}, ‖v i.val‖ ^ 2) = ∑ i ∈ I, ‖v i‖ ^ 2 :=
            (Finset.sum_subtype I (fun _ => Iff.rfl) (fun i => ‖v i‖ ^ 2)).symm
          _ ≤ ∑ i : Fin D, ‖v i‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ => sq_nonneg _)
          _ = ∑ j : {j : Fin D // j ∈ J}, ‖x.ofLp j‖ ^ 2 := by
            have hj (j : {j : Fin D // j ∈ J}) : v j.val = x.ofLp j := by
              simp [v, j.property]
            simp only [← hj]
            rw [← Finset.sum_subtype J (fun _ => Iff.rfl) (fun j => ‖v j‖ ^ 2)]
            calc
              (∑ i : Fin D, ‖v i‖ ^ 2) = ∑ i : Fin D, if i ∈ J then ‖v i‖ ^ 2 else 0 := by
                apply Finset.sum_congr rfl
                intro i _
                by_cases hi : i ∈ J <;> simp [v, hi]
              _ = ∑ i ∈ J, ‖v i‖ ^ 2 := by
                rw [← Finset.sum_filter]
                congr 1
                ext i
                simp
    have hL (k : Fin 3) : N.layerSSNP k ≤ 1 := by
      unfold ReLUNet.layerSSNP
      apply Real.sSup_le _ zero_le_one
      rintro a ⟨I, J, _, _, rfl⟩
      exact hSub k I J
    have hAffine (k : Fin 3) (x : Fin D → ℝ) : N.affine k x = x := by
      funext i
      change (∑ j : Fin D, (1 : Matrix (Fin D) (Fin D) ℝ) i j * x j) + 0 = x i
      simp [Matrix.one_apply]
    refine ⟨N.eval, ⟨by decide, hG, N, ?_, ?_, rfl⟩, ?_⟩
    · intro k
      change m + 1 ≤ 2 * (m + 1) + 1
      omega
    · rw [hG1]
      calc
        N.ssnp ≤ ∏ _ : Fin 3, (1 : ℝ) :=
          Finset.prod_le_prod (fun k _ => hLayerNonneg N k) (fun k _ => hL k)
        _ = 1 := by simp
    · intro H z hH hz
      have hH0 : H = 0 := le_antisymm (hH.2.trans_eq hB0) hH.1
      have ht : T z = 0 := by simp [T, hR0]
      rw [ht, min_eq_left (le_of_eq hH0)]
      let x : Fin D → ℝ := prepend hd H z
      have hx (i : Fin D) : 0 ≤ x i := by
        change 0 ≤ Fin.cons (α := fun _ => ℝ) H z i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hH.1
        · exact (hz _).1
      change N.eval x = x
      have he (k : ℕ) (hk : k ≤ 2) : N.hiddenEval x k hk = x := by
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [ReLUNet.hiddenEval, ih (by omega), hAffine, relu, max_eq_left (hx _)]
      funext i
      simp only [ReLUNet.eval, he, hAffine]
      rfl
  /- @proof-region region.root.1395e12191c1 end -/

end

end Statlib.Imported
