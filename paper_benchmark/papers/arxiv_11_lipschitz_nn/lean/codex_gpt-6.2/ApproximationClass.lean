import Scale
import Rates
import TaylorGrid

open scoped NNReal Matrix

namespace LipschitzApproximation

def IsSSNN {d : ℕ} (N : Network d 1) (L W : ℕ) (G : ℝ) : Prop :=
  N.depth = L ∧ N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G

noncomputable def uniformError {d : ℕ} (f : Point d → ℝ) (N : Network d 1) : ℝ :=
  sSup ((fun x => |f x - N.scalar x.ofLp|) '' cube d)

theorem uniformError_le_of_pointwise {d : ℕ} {f : Point d → ℝ} {N : Network d 1}
    {ε : ℝ} (h : ∀ x ∈ cube d, |f x - N.scalar x.ofLp| ≤ ε) :
    uniformError f N ≤ ε := by
  have hzero : (0 : Point d) ∈ cube d := by intro i; simp
  apply csSup_le ⟨_, Set.mem_image_of_mem _ hzero⟩
  rintro z ⟨x, hx, rfl⟩
  exact h x hx

theorem Network.pad_to_depth {d : ℕ} (N : Network d 1) {L W : ℕ} {G M : ℝ}
    (hL : N.depth ≤ L) (hW : N.width ≤ W) (hG : (N.ssnp : ℝ) ≤ G)
    (hM : ∀ x ∈ cube d, -M ≤ N.scalar x.ofLp) :
    ∃ P : Network d 1, IsSSNN P L W G ∧ ∀ x ∈ cube d, P.scalar x.ofLp = N.scalar x.ofLp := by
  refine ⟨N.pad ![M] (L-N.depth), ⟨?_, by simpa, ?_⟩, ?_⟩
  · simp [Nat.add_sub_of_le hL]
  · exact (NNReal.coe_le_coe.mpr (N.ssnp_pad_le _ _)).trans hG
  · intro x hx
    have he := N.eval_pad x.ofLp ![M] (L-N.depth) (fun i => by
      fin_cases i
      exact neg_le_iff_add_nonneg.mp (hM x hx))
    exact congrFun he 0

theorem zeroNetwork_correct (d L : ℕ) :
    ∃ N : Network d 1, IsSSNN N L (max d 1) 0 ∧ ∀ x, N.scalar x = 0 := by
  let A : Network d 1 := .constant d 0
  let N := A.pad 0 L
  refine ⟨N, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [N, A, Network.constant, Network.depth]
  · simp [N, A, Network.constant, Network.width]
  · have h := (Network.ssnp_pad_le A 0 L).trans (le_of_eq (Network.ssnp_constant d (0 : Vec 1)))
    exact_mod_cast h
  · intro x
    change (A.pad 0 L).eval x 0 = 0
    rw [Network.eval_pad _ _ _ _ (by simp [A]), show A.eval x = 0 by simp [A]]
    rfl

theorem lnn_holder_approx_zero {d : ℕ} {s : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s 0 f) :
    ∃ C G : ℝ, ∃ W : ℕ, 1 ≤ C ∧ 1 ≤ G ∧ 0 < W ∧
      ∀ D : ℕ, 0 < D → ∃ N : Network d 1,
        IsSSNN N (targetDepth C D) W (max 1 0 * G) ∧
        uniformError f N ≤ C * 0 * (D : ℝ) ^ (-s / (d : ℝ)) := by
  refine ⟨1, 1, max d 1, le_rfl, le_rfl, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), ?_⟩
  intro D _
  obtain ⟨N, hN, hz⟩ := zeroNetwork_correct d (targetDepth 1 D)
  refine ⟨N, ⟨hN.1, hN.2.1, hN.2.2.trans (by norm_num)⟩, ?_⟩
  simp only [mul_zero, zero_mul]
  apply uniformError_le_of_pointwise
  intro x hx
  simp [hf.eq_zero_on_cube hx, hz]

noncomputable def scaleRead (c : ℝ≥0) : Affine 1 1 :=
  ⟨(c : ℝ) • 1, 0⟩

noncomputable def scaleNetwork {d : ℕ} (c : ℝ≥0) (N : Network d 1) : Network d 1 :=
  (Network.output (scaleRead c)).comp N

theorem scaleNetwork_eval {d : ℕ} (c : ℝ≥0) (N : Network d 1) (x : Vec d) :
    (scaleNetwork c N).scalar x = (c : ℝ) * N.scalar x := by
  simp [scaleNetwork, Network.scalar, Network.eval, Affine.eval, scaleRead, Matrix.smul_mulVec]

theorem scaleNetwork_ssnn {d L W : ℕ} {G : ℝ} {N : Network d 1}
    (hN : IsSSNN N L W G) (hW : 1 ≤ W) (c : ℝ≥0) :
    IsSSNN (scaleNetwork c N) L W ((c : ℝ)*G) := by
  refine ⟨by simp [scaleNetwork, Network.depth, hN.1], ?_, ?_⟩
  · exact (Network.width_comp_le _ _).trans (max_le hW hN.2.1)
  · have h : (Network.output (scaleRead c)).ssnp ≤ c := by
      refine (Network.ssnp_output_le _).trans ?_
      rw [scaleRead, spectral_smul]
      exact (mul_le_mul' le_rfl (spectral_one_le _)).trans (mul_one _).le
    exact (Network.ssnp_comp_le_real _ _).trans
      (mul_le_mul (NNReal.coe_le_coe.mpr h) hN.2.2 (by positivity) c.coe_nonneg)

theorem HolderOnCube.normalize {d : ℕ} {s B : ℝ} {f : Point d → ℝ}
    (hB : 0 < B) (hf : HolderOnCube s B f) :
    HolderOnCube s 1 (fun x => B⁻¹ * f x) := by
  simpa [abs_of_nonneg (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne'] using hf.smul B⁻¹

theorem restore_scale {d L W : ℕ} {B G ε : ℝ} {f : Point d → ℝ} {N : Network d 1}
    (hB : 0 < B) (hG : 0 ≤ G) (hW : 1 ≤ W) (hN : IsSSNN N L W G)
    (h : ∀ x ∈ cube d, |B⁻¹ * f x - N.scalar x.ofLp| ≤ ε) :
    ∃ M : Network d 1, IsSSNN M L W (max 1 B * G) ∧ uniformError f M ≤ B * ε := by
  let c : ℝ≥0 := ⟨B, hB.le⟩
  let M := scaleNetwork c N
  have hM := scaleNetwork_ssnn hN hW c
  refine ⟨M, ⟨hM.1, hM.2.1, hM.2.2.trans ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hG
  · apply uniformError_le_of_pointwise
    intro x hx
    rw [show M.scalar x.ofLp = (c : ℝ) * N.scalar x.ofLp from scaleNetwork_eval _ _ _]
    change |f x - B * N.scalar x.ofLp| ≤ _
    have he : f x - B * N.scalar x.ofLp = B * (B⁻¹*f x - N.scalar x.ofLp) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    rw [he, abs_mul, abs_of_nonneg hB.le]
    exact mul_le_mul_of_nonneg_left (h x hx) hB.le

end LipschitzApproximation
