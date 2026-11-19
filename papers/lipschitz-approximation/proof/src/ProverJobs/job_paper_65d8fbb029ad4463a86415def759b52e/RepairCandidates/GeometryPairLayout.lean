import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

def geometryPairLayout (Carry Tail Coord I J:Type) (Etail:Tail≃I⊕J) :
    (Carry⊕((Tail×Fin 2)⊕Coord))≃(Carry⊕Coord)⊕((I×Fin 2)⊕(J×Fin 2)):=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm).trans
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.prodCongr Etail (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)))

theorem geometryPairLayout_carry (Carry Tail Coord I J:Type) (Etail:Tail≃I⊕J) (c:Carry) :
    (geometryPairLayout Carry Tail Coord I J Etail).symm (Sum.inl (Sum.inl c))=Sum.inl c:=rfl

theorem geometryPairLayout_coord (Carry Tail Coord I J:Type) (Etail:Tail≃I⊕J) (c:Coord) :
    (geometryPairLayout Carry Tail Coord I J Etail).symm (Sum.inl (Sum.inr c))=Sum.inr (Sum.inr c):=rfl

theorem geometryPairLayout_pair (Carry Tail Coord I J:Type) (Etail:Tail≃I⊕J) (i:I) (g:Fin 2) :
    (geometryPairLayout Carry Tail Coord I J Etail).symm (Sum.inr (Sum.inl (i,g)))=
      Sum.inr (Sum.inl (Etail.symm (Sum.inl i),g)):=rfl

theorem concrete_decoder_width_budget (n q d S B W0 Wgeo Q:ℕ) (hd:2 ≤ d) (hn:2 ≤ n) (hnd:n ≤ d) (hq:q ≤ d)
    (hS:S=2^n+3*n-2) (hB:B=S+n+1) (hW0:W0=B+(d-n)) (hWgeo:Wgeo=W0+2*d) (hQ:Q=W0+q) :
    max (Wgeo+3) (Q+2*q) ≤ 2^d+7*d := by
  have hp:2^n ≤ 2^d:=Nat.pow_le_pow_right (by omega) hnd
  have hmul:2 ≤ 3*n:=(by norm_num:2 ≤ 3*2).trans (Nat.mul_le_mul_left 3 hn)
  have ht:2 ≤ 2^n+3*n:=hmul.trans (Nat.le_add_left _ _)
  have hs:S+2=2^n+3*n:=by rw[hS,Nat.sub_add_cancel ht]
  have hw:W0+1=2^n+3*n+d:=by omega
  have hgeo:Wgeo+1=2^n+3*n+3*d:=by omega
  have hqq:Q+1=2^n+3*n+d+q:=by omega
  apply max_le <;> omega
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.concrete_decoder_width_budget

