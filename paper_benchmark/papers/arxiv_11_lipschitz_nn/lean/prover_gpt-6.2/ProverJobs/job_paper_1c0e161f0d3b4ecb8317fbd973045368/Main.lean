import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Vocabulary
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.ProvedNodes
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Base

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open MultivariateReset

theorem paper_1c0e161f0d3b4ecb8317fbd973045368 :
    
    (∀ (din dout D W : ℕ) (N : ReLUNet din dout D),
      N.widthLE W → 1 ≤ D → 0 < N.ssnp → ∀ c : ℝ, 0 < c →
        ∃ N' : ReLUNet din dout D,
          (∀ k : Fin (D + 2), N'.p k.val = N.p k.val) ∧
          N'.eval = N.eval ∧
          ∀ k : Fin (D + 1),
            N'.layerSSNP k = (if k.val = 0 then c else if k.val = D then N.ssnp / c else 1)) ∧
    
    (∀ (din mid dout D1 D2 W1 W2 : ℕ)
        (N1 : ReLUNet din mid D1) (N2 : ReLUNet mid dout D2),
      N1.widthLE W1 → N2.widthLE W2 →
        ∃ N' : ReLUNet din dout (D1 + D2),
          N'.widthLE (max W1 W2) ∧ N'.eval = N2.eval ∘ N1.eval ∧
          N'.ssnp ≤ N2.ssnp * N1.ssnp) ∧
    
    (∀ (m D : ℕ) (hm : 0 < m) (din dout W : Fin m → ℕ)
        (N : (j : Fin m) → ReLUNet (din j) (dout j) D),
      (∀ j : Fin m, (N j).widthLE (W j)) →
        ∃ N' : ReLUNet (∑ j, din j) (∑ j, dout j) D,
          N'.widthLE (∑ j, W j) ∧
          (∀ xs : (j : Fin m) → Fin (din j) → ℝ,
            N'.eval (concatBlocks xs) = concatBlocks (fun j => (N j).eval (xs j))) ∧
          (∀ k : Fin (D + 1),
            N'.layerSSNP k ≤ (Finset.univ : Finset (Fin m)).sup'
              ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => (N j).layerSSNP k)) ∧
          (∀ (refIn refOut : ℕ) (Nref : ReLUNet refIn refOut D),
            (∀ j : Fin m,
              (⟨din j, dout j, N j⟩ : Σ a : ℕ, Σ b : ℕ, ReLUNet a b D) =
                ⟨refIn, refOut, Nref⟩) → N'.ssnp ≤ Nref.ssnp)) ∧
    
    (∀ (din dout D W : ℕ) (N : ReLUNet din dout D),
      N.widthLE W → ∀ K : Set (Fin din → ℝ),
      (∃ lower : Fin dout → ℝ, ∀ x : Fin din → ℝ, x ∈ K →
        ∀ i : Fin dout, lower i ≤ N.eval x i) →
      ∀ q : ℕ, ∃ N' : ReLUNet din dout (D + q),
        N'.widthLE W ∧ Set.EqOn N'.eval N.eval K ∧ N'.ssnp ≤ N.ssnp ∧
        (dout = 1 → N'.ssnp = N.ssnp))
:= by
  /- @proof-region region.root.9aa0e5091cac begin -/
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro din dout D W N _ hD hssnp c hc
    exact ssnp_positive_rescaling_8aa9100c din dout D N hD hssnp c hc
  · intro din mid dout D1 D2 W1 W2 N1 N2 hW1 hW2
    exact ssnp_affine_interface_composition_5b5a482b din mid dout D1 D2 W1 W2 N1 N2 hW1 hW2
  · intro m D hm din dout W N hwidth
    obtain ⟨P, hPwidth, hPeval, hPlayer⟩ :=
      ssnp_parallel_layer_bounds_0f5994b4 m D hm din dout W N hwidth
    refine ⟨P, hPwidth, hPeval, hPlayer, ?_⟩
    intro refIn refOut Nref href
    have hbranch (k : Fin (D + 1)) (j : Fin m) :
        (N j).layerSSNP k = Nref.layerSSNP k :=
      congrArg (fun s : Σ a : ℕ, Σ b : ℕ, ReLUNet a b D => s.2.2.layerSSNP k) (href j)
    unfold ReLUNet.ssnp
    apply Finset.prod_le_prod
    · intro k _
      unfold ReLUNet.layerSSNP
      apply Real.sSup_nonneg
      intro a ha
      obtain ⟨I, J, _, _, rfl⟩ := ha
      unfold ReLUNet.submatrixNorm
      split <;> positivity
    · intro k _
      refine (hPlayer k).trans (Finset.sup'_le _ _ ?_)
      intro j _
      exact (hbranch k j).le
  · intro din dout D W N hWidth K hLower q
    by_cases hq : q = 0
    · subst q
      rw [Nat.add_zero]
      exact ⟨N, hWidth, fun _ _ => rfl, le_rfl, fun _ => rfl⟩
    · obtain ⟨lower, hlower⟩ := hLower
      exact ssnp_positive_depth_padding_78838dc4 din dout D W N hWidth K lower hlower q
        (by omega)
  /- @proof-region region.root.9aa0e5091cac end -/

end

end Statlib.Imported

-- Paper root revision 92f6c349-b890-4037-9ca5-9101159bc1b4
