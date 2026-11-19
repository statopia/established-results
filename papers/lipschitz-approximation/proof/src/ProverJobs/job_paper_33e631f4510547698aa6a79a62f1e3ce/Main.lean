import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_33e631f4510547698aa6a79a62f1e3ce :
    
    (∀ (D : ℕ) (p : ℕ → ℕ) (w : ℕ) (Theta : SSNP.Representation D p),
      1 ≤ D → SSNP.width D p ≤ w → 0 < SSNP.rho Theta →
      ∀ c : ℝ, 0 < c →
        ∃ Theta' : SSNP.Representation D p,
          SSNP.netFun Theta' = SSNP.netFun Theta ∧
          (∀ j : Fin (D + 1),
            SSNP.ssnp Theta' j =
              (if j.val = 0 then c
               else if j.val = D then SSNP.rho Theta / c else 1))) ∧
    
    (∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ) (w1 w2 : ℕ)
        (Theta1 : SSNP.Representation D1 p1) (Theta2 : SSNP.Representation D2 p2),
      SSNP.width D1 p1 ≤ w1 → SSNP.width D2 p2 ≤ w2 →
      (hcomp : p1 (D1 + 1) = p2 0) →
        ∃ (p : ℕ → ℕ) (Theta : SSNP.Representation (D1 + D2) p)
            (hin : p 0 = p1 0) (hout : p (D1 + D2 + 1) = p2 (D2 + 1)),
          SSNP.width (D1 + D2) p ≤ max w1 w2 ∧
          (∀ x : Fin (p 0) → ℝ,
            SSNP.netFun Theta x =
              fun k => SSNP.netFun Theta2
                (fun j => SSNP.netFun Theta1 (fun i => x (Fin.cast hin.symm i))
                  (Fin.cast hcomp.symm j))
                (Fin.cast hout k)) ∧
          SSNP.rho Theta ≤ SSNP.rho Theta2 * SSNP.rho Theta1) ∧
    
    (∀ (D m : ℕ) (hm : 1 ≤ m) (p : Fin m → ℕ → ℕ) (w : Fin m → ℕ)
        (Theta : (j : Fin m) → SSNP.Representation D (p j)),
      (∀ j : Fin m, SSNP.width D (p j) ≤ w j) →
        ∃ (p' : ℕ → ℕ) (Theta' : SSNP.Representation D p')
            (hin : p' 0 = ∑ j : Fin m, p j 0)
            (hout : p' (D + 1) = ∑ j : Fin m, p j (D + 1)),
          SSNP.width D p' ≤ ∑ j : Fin m, w j ∧
          (∀ (x : (j : Fin m) → Fin (p j 0) → ℝ) (k : Fin (p' (D + 1))),
            SSNP.netFun Theta' (fun i => SSNP.flatten x (Fin.cast hin i)) k =
              SSNP.flatten (fun j => SSNP.netFun (Theta j) (x j)) (Fin.cast hout k)) ∧
          (∀ jj : Fin (D + 1),
            SSNP.ssnp Theta' jj ≤ sSup {v : ℝ | ∃ j : Fin m, v = SSNP.ssnp (Theta j) jj})) ∧
    
    (∀ (D : ℕ) (p : ℕ → ℕ) (w : ℕ) (Theta : SSNP.Representation D p),
      SSNP.width D p ≤ w →
      ∀ m : ℕ, 1 ≤ m →
        ∃ (pm : ℕ → ℕ) (Thetam : SSNP.Representation D pm)
            (hin : pm 0 = ∑ _j : Fin m, p 0)
            (hout : pm (D + 1) = ∑ _j : Fin m, p (D + 1)),
          SSNP.width D pm ≤ ∑ _j : Fin m, w ∧
          (∀ (x : (j : Fin m) → Fin (p 0) → ℝ) (k : Fin (pm (D + 1))),
            SSNP.netFun Thetam (fun i => SSNP.flatten x (Fin.cast hin i)) k =
              SSNP.flatten (fun j => SSNP.netFun Theta (x j)) (Fin.cast hout k)) ∧
          SSNP.rho Thetam ≤ SSNP.rho Theta) ∧
    
    (∀ (D : ℕ) (p : ℕ → ℕ) (w : ℕ) (Theta : SSNP.Representation D p)
        (K : Set (Fin (p 0) → ℝ)),
      SSNP.width D p ≤ w →
      (∃ C : Fin (p (D + 1)) → ℝ,
        ∀ x ∈ K, ∀ i : Fin (p (D + 1)), 0 ≤ SSNP.netFun Theta x i + C i) →
      ∀ q : ℕ,
        ∃ (pq : ℕ → ℕ) (Thetaq : SSNP.Representation (D + q) pq)
            (hin : pq 0 = p 0) (hout : pq (D + q + 1) = p (D + 1)),
          SSNP.width (D + q) pq ≤ w ∧
          (∀ x ∈ K,
            SSNP.netFun Thetaq (fun i => x (Fin.cast hin i)) =
              fun k => SSNP.netFun Theta x (Fin.cast hout k)) ∧
          SSNP.rho Thetaq ≤ SSNP.rho Theta ∧
          (p (D + 1) = 1 → SSNP.rho Thetaq = SSNP.rho Theta))
:= by
  /- @proof-region region.root.73b2fa5d178e begin -/
  have ssnp_nonneg : ∀ {D : ℕ} {p : ℕ → ℕ} (Theta : SSNP.Representation D p) (j : Fin (D + 1)),
      0 ≤ SSNP.ssnp Theta j := by
    intro D p Theta j
    unfold SSNP.ssnp
    apply Real.sSup_nonneg
    rintro v ⟨I, hI, J, hJ, hv⟩
    rw [hv]
    exact Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D p w Theta hD hw hrho c hc
    exact statopia_math_node_2985195514_dbad8386 D p w Theta hD hw hrho c hc
  · intro D1 D2 p1 p2 w1 w2 Theta1 Theta2 hw1 hw2 hcomp
    exact statopia_math_node_1922570778_ad96a836 D1 D2 p1 p2 w1 w2 Theta1 Theta2 hw1 hw2 hcomp
  · intro D m hm p w Theta hw
    exact statopia_math_node_1448437971_b875e741 D m hm p w Theta hw
  · intro D p w Theta hw m hm
    obtain ⟨pm, Thetam, hin, hout, hwidth, hfun, hssnp⟩ :=
      statopia_math_node_1448437971_b875e741 D m hm (fun _ => p) (fun _ => w) (fun _ => Theta) (fun _ => hw)
    refine ⟨pm, Thetam, hin, hout, hwidth, hfun, ?_⟩
    have hle : ∀ jj : Fin (D + 1), SSNP.ssnp Thetam jj ≤ SSNP.ssnp Theta jj := by
      intro jj
      refine le_trans (hssnp jj) ?_
      apply Real.sSup_le
      · rintro v ⟨j, rfl⟩
        exact le_rfl
      · exact ssnp_nonneg Theta jj
    have hprod :
        (Finset.univ : Finset (Fin (D + 1))).prod (fun jj => SSNP.ssnp Thetam jj) ≤
          (Finset.univ : Finset (Fin (D + 1))).prod (fun jj => SSNP.ssnp Theta jj) :=
      Finset.prod_le_prod (fun jj _ => ssnp_nonneg Thetam jj) (fun jj _ => hle jj)
    simpa [SSNP.rho] using hprod
  · intro D p w Theta K hw hC q
    exact statopia_math_node_2020626336_40b7be6b D p w Theta K hw hC q
  /- @proof-region region.root.73b2fa5d178e end -/

end Statlib.Imported

