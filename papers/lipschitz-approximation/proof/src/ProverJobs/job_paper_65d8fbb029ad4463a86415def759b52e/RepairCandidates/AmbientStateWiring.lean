import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

def ambientStateWiring (P Y A J U V:Type) :
    (((P⊕(Y⊕A))⊕(J⊕U))⊕V) ≃ (P⊕(Y⊕J))⊕(U⊕(A⊕V)) where
  toFun x:=match x with
    | Sum.inl (Sum.inl (Sum.inl p))=>Sum.inl (Sum.inl p)
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl y)))=>Sum.inl (Sum.inr (Sum.inl y))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr a)))=>Sum.inr (Sum.inr (Sum.inl a))
    | Sum.inl (Sum.inr (Sum.inl j))=>Sum.inl (Sum.inr (Sum.inr j))
    | Sum.inl (Sum.inr (Sum.inr u))=>Sum.inr (Sum.inl u)
    | Sum.inr v=>Sum.inr (Sum.inr (Sum.inr v))
  invFun x:=match x with
    | Sum.inl (Sum.inl p)=>Sum.inl (Sum.inl (Sum.inl p))
    | Sum.inl (Sum.inr (Sum.inl y))=>Sum.inl (Sum.inl (Sum.inr (Sum.inl y)))
    | Sum.inl (Sum.inr (Sum.inr j))=>Sum.inl (Sum.inr (Sum.inl j))
    | Sum.inr (Sum.inl u)=>Sum.inl (Sum.inr (Sum.inr u))
    | Sum.inr (Sum.inr (Sum.inl a))=>Sum.inl (Sum.inl (Sum.inr (Sum.inr a)))
    | Sum.inr (Sum.inr (Sum.inr v))=>Sum.inr v
  left_inv x:=by rcases x with ((p|(y|a))|(j|u))|v <;> rfl
  right_inv x:=by rcases x with (p|(y|j))|(u|(a|v)) <;> rfl

end LipschitzIntermediateRepair

