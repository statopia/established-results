import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.Conditional72

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000

theorem source_outer72_nested_general (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (J r M : ℕ) (f : (Fin d→ℝ)→ℝ) (B : ℝ) (hB : 1 ≤ B)
    (A : Type) [Fintype A] [DecidableEq A] (hA : 0<Fintype.card A)
    (hcard : Fintype.card A ≤ Nd d) (V : A→Type) [∀a,Fintype (V a)] [∀a,DecidableEq (V a)]
    (hn : ∀a,0 < Fintype.card (V a))
    (D : (a:A)→V a→ℕ) (hD : ∀a i,1 ≤ D a i)
    (N : (a:A)→(i:V a)→ReLUNet (20*d*4^d) (D a i))
    (c err : (a:A)→V a→ℝ) (U : (a:A)→V a→(Fin d→ℝ)→ℝ)
    (hc : ∀a i,0 ≤ c a i)
    (hrho : ∀a i,(N a i).rho d ≤ Gd d)
    (hbound : ∀a i,∀x∈unitCube d,|netFun (N a i) x| ≤ (4:ℝ)^d)
    (hcSum : ∀a,(∑i,c a i) ≤ (2:ℝ)^d*(Qds d s)^(d-1))
    (hdepth : ∀a,(∑i : V a,((D a i:ℝ)+1)) ≤
      B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1))
    (hdecomp : ∀x∈unitCube d,TKr r (2^J) f x=∑a,∑i,U a i x)
    (herror : ∀a i,∀x∈unitCube d,|c a i*netFun (N a i) x-U a i x| ≤ err a i)
    (herrSum : ∀a,(∑i,err a i) ≤ (2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ)))) :
    ∃(W D : ℕ)(N : ReLUNet W D),1 ≤ D ∧ W ≤ Wd d ∧
      (D:ℝ) ≤ ((Nd d:ℝ)*B+1)*((2:ℝ)^J)^d+
        ((Nd d:ℝ)*B+1)*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
      N.rho d ≤ Gds d s ∧ ∀x∈unitCube d,
        |netFun N x-TKr r (2^J) f x| ≤
          (2:ℝ)^(3*d)*(Nd d:ℝ)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) := by
  classical
  have hN1 : (1:ℝ) ≤ (Nd d:ℝ) := by exact_mod_cast (show 1 ≤ Nd d by omega)
  have hBN : (1:ℝ) ≤ (Nd d:ℝ)*B := by nlinarith
  let I := (a:A)×V a
  have hV : 0<Fintype.card I := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hA
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (hn a)
    exact Fintype.card_pos_iff.mpr ⟨⟨a,v⟩⟩
  have hdc : d ≤ 20*d*4^d := by
    have hp : 1 ≤ 4^d := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hcardr : (Fintype.card A:ℝ) ≤ (Nd d:ℝ) := by exact_mod_cast hcard
  have sum_bound (g : (a:A)→V a→ℝ) (R : ℝ) (hR : 0 ≤ R)
      (hg : ∀a,(∑i,g a i) ≤ R) :
      (∑v:I,g v.1 v.2) ≤ (Nd d:ℝ)*R := by
    rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑a:A,R := Finset.sum_le_sum (fun a _=>hg a)
      _ = (Fintype.card A:ℝ)*R := by simp
      _ ≤ (Nd d:ℝ)*R := mul_le_mul_of_nonneg_right hcardr hR
  apply source_outer72_from_family d hd s J r M f ((Nd d:ℝ)*B) hBN I hV
    (fun _=>20*d*4^d) (fun v=>D v.1 v.2) (fun _=>hdc)
    (fun v=>hD v.1 v.2) (fun v=>N v.1 v.2) (fun v=>c v.1 v.2)
    (fun v=>err v.1 v.2) (fun v=>U v.1 v.2) (fun v=>hc v.1 v.2)
  · have hs : Finset.univ.sup (fun _ : I=>20*d*4^d) ≤ 20*d*4^d :=
      Finset.sup_le (fun _ _=>le_rfl)
    unfold Wd
    omega
  · exact fun v=>hrho v.1 v.2
  · exact fun v=>hbound v.1 v.2
  · have hR0 : 0 ≤ (2:ℝ)^d*(Qds d s)^(d-1) := by
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp hA
      exact (Finset.sum_nonneg (fun i _=>hc a i)).trans (hcSum a)
    have hh := sum_bound c ((2:ℝ)^d*(Qds d s)^(d-1)) hR0 hcSum
    nlinarith [hh]
  · have hh := sum_bound (fun a i=>(D a i:ℝ)+1)
      (B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1)) (by positivity) hdepth
    nlinarith [hh]
  · intro x hx
    change TKr r (2^J) f x=∑v:(a:A)×V a,U v.1 v.2 x
    rw [Fintype.sum_sigma]
    exact hdecomp x hx
  · exact fun v=>herror v.1 v.2
  · have hh := sum_bound err ((2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))))
      (by positivity) herrSum
    nlinarith [hh]
#print axioms source_outer72_nested_general
end
end Statlib.Imported

