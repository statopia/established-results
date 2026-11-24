import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46.Prefix_1
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Main

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]
/-- **Weighted score concentration** (Proposition "Weighted score concentration", for the
fixed-target weighted tensor trace-regression model of "Definitions and notation").

There exist universal constants `C₁, C > 0` (depending on nothing — not on the dimensions `n_r`,
the distributions, the design/weights, the sample sizes `m_{s'}`, the active families
`I_LR, I_SP`, the bandwidth `h`, nor on `t`) such that, under Assumption
`ass:score_tail_regularity` (mutual independence of the centered scores `𝒰_j`, finite variance
scales, and the `ψ₁`-Orlicz envelope bounds with constants `K_LR,l`, `K_SP,p`, `K_F`, the last
one imposed only when the Frobenius score bound is used), for every `t ≥ 1`:

* `ℙ {W_LR > ω_LR(t)} ≤ (1/2) e^{-t}`  (whenever the LR family is active),
* `ℙ {W_SP > ω_SP(t)} ≤ e^{-t}`        (whenever the SP family is active),
* `ℙ {‖𝒵‖_F > ω_F(t)} ≤ 2 e^{-t}`      (whenever the Frobenius envelope is imposed),

and consequently the three score bounds hold simultaneously with probability at least
`1 - (7/2) e^{-t}`; moreover the required event (the LR and SP events when at least one
degree-one family is active, and the Frobenius event when both are absent) has probability at
least `1 - 2 e^{-t}` in every configuration. Absent families are omitted: with `W := 0` and
`ω := 0` for an empty active family, the corresponding inequalities are vacuous. `K_LR`, `K_SP`
(cardinalities) occur only through `u_l`, `v_p`. The zero-variance case of a scale `σ` is split
off in `ellFactor`.

The ambient object `F` is a `SourceTensorFrame k E`: a tensor frame *together with* the paper's
frame-dimension axiom `n_l · m_l = ∏_r n_r` recorded as a structure field (see
`SourceTensorFrame.frame_dim`). This is the source's definition of a tensor frame — it ties the
mode-`l` unfolding to the mode sizes, giving `F.ncols l = qdim F l = ∏_{r≠l} n_r` — so the
quantifier domain of `F` is exactly the source's class of frames; no extra hypothesis stands in for
the axiom. The dimension conditions `k ≥ 1` and `n_r ≥ 1` are the hypotheses `hk` and `hnrow`.
The nonnegative kernel `K`, the bandwidth `h > 0`, the weights
`w_h(s',s) = K((s'-s)/h) / ∑_v K((v-s)/h)` and the coefficients `a_j = w_h(s',s)/m_{s'}` are the
deterministic design data of the sibling development (`HetDesign`; `Jidx D` is the local index
set `J_s`, `afun D j` is `a_j`), so they enter through the vocabulary rather than as separate
parameters — exactly as the source conditions on the deterministic weights. Likewise `𝒵` is
`Zscore D X y P` and the mode-`l`/mode-`p` unfoldings are `F.unf l`, `F.unf p`. -/
theorem paper_fa341fb857e343928db836ec50a55c46 :
    ∃ C1 C : ℝ, 0 < C1 ∧ 0 < C ∧
      ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
        {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (D : HetDesign d) (F : SourceTensorFrame k E) (hk : 0 < k)
        (hnrow : ∀ r : Fin k, 0 < F.nrows r)
        (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ)
        (hX : ∀ j, Measurable (X j)) (hy : ∀ j, Measurable (y j))
        (hYX : ∀ j ∈ Jidx D, Integrable (fun ω => y j ω • X j ω) P)
        (hU2 : ∀ j ∈ Jidx D, MemLp (centeredScore D X y P j) 2 P)
        (hindep : iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} =>
          centeredScore D X y P (j : HetIdx D)) P)
        (I_LR I_SP : Finset (Fin k)) (KLRl KSPp : Fin k → ℝ) (KF : ℝ)
        (hKLR : ∀ l ∈ I_LR, 0 ≤ KLRl l ∧ ∀ j ∈ Jidx D,
          psiOne (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm
            (F.unf l (centeredScore D X y P j ω))) P ≤ ENNReal.ofReal (KLRl l))
        (hKSP : ∀ p ∈ I_SP, 0 ≤ KSPp p ∧ ∀ j ∈ Jidx D, ∀ r : Fin (F.nrows p),
          psiOne (fun ω => Real.sqrt (∑ c : Fin (F.ncols p),
            (((F.unf p (centeredScore D X y P j ω)) r c) ^ 2))) P
            ≤ ENNReal.ofReal (KSPp p))
        (t : ℝ) (ht : 1 ≤ t),
          (I_LR.Nonempty →
            P {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) >
                  omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t}
                ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-t)))
          ∧ (I_SP.Nonempty →
            P {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) >
                  omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t}
                ≤ ENNReal.ofReal (Real.exp (-t)))
          ∧ ((0 ≤ KF ∧ ∀ j ∈ Jidx D,
                psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
              P {ω | ‖Zscore D X y P ω‖ > omegaF D F.toTensorFrame X y P KF C C1 t}
                ≤ ENNReal.ofReal (2 * Real.exp (-t)))
          ∧ ((0 ≤ KF ∧ ∀ j ∈ Jidx D,
                psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
              I_LR.Nonempty → I_SP.Nonempty →
              ENNReal.ofReal (1 - 7 / 2 * Real.exp (-t)) ≤
                P {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω)
                        ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t
                      ∧ WSP F.toTensorFrame I_SP (Zscore D X y P ω)
                        ≤ omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t
                      ∧ ‖Zscore D X y P ω‖ ≤ omegaF D F.toTensorFrame X y P KF C C1 t})
          ∧ (0 < I_LR.card + I_SP.card →
              ENNReal.ofReal (1 - 2 * Real.exp (-t)) ≤
                P {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω)
                        ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t
                      ∧ WSP F.toTensorFrame I_SP (Zscore D X y P ω)
                        ≤ omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t})
          ∧ (I_LR.card + I_SP.card = 0 →
              (0 ≤ KF ∧ ∀ j ∈ Jidx D,
                psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
              ENNReal.ofReal (1 - 2 * Real.exp (-t)) ≤
                P {ω | ‖Zscore D X y P ω‖ ≤ omegaF D F.toTensorFrame X y P KF C C1 t}) := by
        exact (@_root_.PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported.statlean_file_goal_1_707a6373b26a)

/-! ### Note on the `HetDesign` / `SourceTensorFrame` facts used by the downstream proof nodes

The LR-tail child (`statopia_math_node_3309087506_2f9cbfba`) needs the source consequences
`ha : ∀ j ∈ Jidx D, 0 ≤ afun D j`, `hncols_one : ∀ l ∈ I_LR, 1 ≤ F.ncols l` and
`hncols_q : ∀ l ∈ I_LR, F.ncols l ≤ qdim F l`. In the source these follow from the deterministic
nonnegative kernel weights `w_h(s',s) = K((s'-s)/h) / ∑_v K((v-s)/h)` together with
`a_j = w_h(s',s)/m_{s'}` and `m_{s'} ≥ 1`, and from the unfolding convention
`F.ncols l = qdim F l` (the mode-`l` unfolding has shape `n_l × ∏_{r≠l} n_r`).

The `TensorFrame` side is the paper's *definition* of a tensor frame. The verified sibling
structure `Statlib.Imported.TensorFrame` records the mode sizes `nrows`, the column counts
`ncols`, the unfoldings `unf`, their positivity and the Frobenius compatibility `frob_norm`, but it
does not record the frame-dimension axiom `n_l · m_l = ∏_r n_r`; a structure declared in that
verified module cannot be extended with a new field from here. The axiom is therefore restored as
the field `SourceTensorFrame.frame_dim` of the local structure `SourceTensorFrame k E` (which
extends the sibling structure), and the theorem above quantifies over `F : SourceTensorFrame k E`.
The axiom is thus part of the *type* of `F` — the quantifier domain is exactly the source's class of
frames — rather than an extra hypothesis on the statement. From `frame_dim` together with `hnrow`,
the shape fact `F.ncols l = qdim F l` follows by `Nat.eq_div_of_mul_eq_left` (rewriting `Ntot F` as
`n_l · ∏_{r≠l} n_r`), so each mode-`l` unfolding has the paper's shape and the matrix-Bernstein
dimension parameters `n_l + ∏_{r≠l} n_r` are the ones entering `omegaLR`. Likewise `ha` is a
`HetDesign` matter (the deterministic nonnegative kernel weights), not a hypothesis of the displayed
proposition. The six displayed conclusions are kept exactly as the source gives them. -/



      end Statlib.Imported

