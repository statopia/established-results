import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Double
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.ReverseBridge
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.SelectedNormalizer
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.GenericReadoutApproximation

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem inter_one_one_dim_scan_product : ∀ (J M : ℕ) (hM : 1≤M) (a : ℕ→ℝ)
    (ha : ∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(a k)^2≤1)
    (habs : ∀k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),|a k|≤Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J)),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=1) (hout : T.dim (T.depth+1)=1),
      1≤T.depth ∧ T.depth≤2*Statlib.Imported.OneDimIntermediateManual.Kj J+M+8 ∧
      (∀j,j≤T.depth+1 → T.dim j≤40) ∧ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤24*Real.exp (7/4) ∧
      ∀x∈Set.Icc (0:ℝ) 1,
        |T.eval (fun _=>x) (Fin.cast hout.symm 0)-
          ((∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)-
            (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x))*
              (1-(∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)/(Statlib.Imported.OneDimIntermediateManual.hj J))|≤
          10*(Statlib.Imported.OneDimIntermediateManual.hj J)*(2:ℝ)^(-(2*(M:ℤ))) := by
  /- @proof-region region.native.InterOne.ScanProduct begin -/
  classical
  have tent_cell_bounds : ∀ (h : ℝ) (hh : 0<h) (k : ℕ) (x : ℝ)
    (hx0 : (k:ℝ)*h≤x) (hx1 : x≤((k:ℝ)+1)*h),
    0≤vTent h k x ∧ vTent h k x≤h/2 ∧
    vTent h k x*(1-vTent h k x/h)=h*((x-(k:ℝ)*h)/h)*(1-(x-(k:ℝ)*h)/h) := by
    intro h hh k x hx0 hx1
    have hb : 0≤h/2-|x-((k:ℝ)+1/2)*h| := by
      have ha : |x-((k:ℝ)+1/2)*h|≤h/2 := (abs_le).2 ⟨by nlinarith,by nlinarith⟩
      linarith
    have hv : vTent h k x=h/2-|x-((k:ℝ)+1/2)*h| := max_eq_left hb
    refine ⟨le_max_right ..,?_,?_⟩
    · rw [hv]
      linarith [abs_nonneg (x-((k:ℝ)+1/2)*h)]
    · rw [hv]
      by_cases hx : x≤((k:ℝ)+1/2)*h
      · rw [abs_of_nonpos (by linarith)]
        field_simp
        <;> ring
      · rw [abs_of_nonneg (by linarith)]
        field_simp
        <;> ring
  have tent_outside_cell : ∀ (h : ℝ) (hh : 0<h) (k j : ℕ) (hjk : j≠k) (x : ℝ)
    (hx0 : (k:ℝ)*h≤x) (hx1 : x≤((k:ℝ)+1)*h),
    vTent h j x=0 := by
    intro h hh k j hjk x hx0 hx1
    have hv : h/2-|x-((j:ℝ)+1/2)*h|≤0 := by
      rcases lt_or_gt_of_ne hjk with Statlib.Imported.OneDimIntermediateManual.hj | Statlib.Imported.OneDimIntermediateManual.hj
      · have hle : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast Statlib.Imported.OneDimIntermediateManual.hj
        have hlo := neg_le_abs (x-((j:ℝ)+1/2)*h)
        have hhi := le_abs_self (x-((j:ℝ)+1/2)*h)
        nlinarith
      · have hle : (k:ℝ)+1≤(j:ℝ) := by exact_mod_cast Statlib.Imported.OneDimIntermediateManual.hj
        have hlo := neg_le_abs (x-((j:ℝ)+1/2)*h)
        nlinarith
    exact max_eq_right hv
  have tent_cell_sums : ∀ (K k : ℕ) (hk : k<K) (h : ℝ) (hh : 0<h) (a : ℕ→ℝ)
    (x : ℝ) (hx0 : (k:ℝ)*h≤x) (hx1 : x≤((k:ℝ)+1)*h),
    (∑j∈Finset.range K,vTent h j x)=vTent h k x ∧
    (∑j∈Finset.range K,Statlib.Imported.OneDimIntermediateManual.relu (a j)*vTent h j x)-
      (∑j∈Finset.range K,Statlib.Imported.OneDimIntermediateManual.relu (-a j)*vTent h j x)=a k*vTent h k x := by
    intro K k hk h hh a x hx0 hx1
    have hsum : ∀b : ℕ→ℝ,(∑j∈Finset.range K,b j*vTent h j x)=b k*vTent h k x := by
      intro b
      apply Finset.sum_eq_single k
      · intro j Statlib.Imported.OneDimIntermediateManual.hj hjk
        rw [tent_outside_cell h hh k j hjk x hx0 hx1,mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hk))
    constructor
    · simpa using hsum (fun _=>1)
    · rw [hsum,hsum,←sub_mul]
      congr 1
      simp only [Statlib.Imported.OneDimIntermediateManual.relu]
      rcases le_total (a k) 0 with ha | ha
      · rw [max_eq_right ha,max_eq_left (by linarith)]
        ring
      · rw [max_eq_left ha,max_eq_right (by linarith)]
        ring
  have interval_grid_cover : ∀ (K : ℕ) (hK : 1≤K) (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1),
    ∃k : ℕ,k<K ∧ (k:ℝ)/(K:ℝ)≤x ∧ x≤((k:ℝ)+1)/(K:ℝ) := by
    intro K hK x hx
    have hKpos : (0:ℝ)<(K:ℝ) := by exact_mod_cast hK
    let n : ℕ := Nat.floor (x*(K:ℝ))
    let k := min n (K-1)
    have hnlow : (n:ℝ)≤x*(K:ℝ) := Nat.floor_le (mul_nonneg hx.1 hKpos.le)
    have hnhi : x*(K:ℝ)<(n:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨k,by dsimp only [k];omega,?_,?_⟩
    · apply (div_le_iff₀ hKpos).2
      have hk : (k:ℝ)≤(n:ℝ) := by exact_mod_cast (Nat.min_le_left n (K-1))
      exact hk.trans hnlow
    · apply (le_div_iff₀ hKpos).2
      by_cases hn : n≤K-1
      · have hk : k=n := min_eq_left hn
        rw [hk]
        exact hnhi.le
      · have hk : k=K-1 := min_eq_right (by omega)
        rw [hk]
        have hcast : ((K-1:ℕ):ℝ)+1=(K:ℝ) := by exact_mod_cast (show K-1+1=K by omega)
        rw [hcast]
        exact mul_le_of_le_one_left hKpos.le hx.2
  have tent_cell_weighted_sum : ∀ (K k : ℕ) (hk : k<K) (h : ℝ) (hh : 0<h) (a : ℕ→ℝ)
    (x : ℝ) (hx0 : (k:ℝ)*h≤x) (hx1 : x≤((k:ℝ)+1)*h),
    (∑j∈Finset.range K,a j*vTent h j x)=a k*vTent h k x := by
    intro K k hk h hh a x hx0 hx1
    apply Finset.sum_eq_single k
    · intro j Statlib.Imported.OneDimIntermediateManual.hj hjk
      rw [tent_outside_cell h hh k j hjk x hx0 hx1,mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hk))
  have scalar_tent_profile_bounds : ∀ (J : ℕ) (a : ℕ→ℝ)
    (ha : ∀k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),|a k|≤Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J))
    (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1),
    let h := Statlib.Imported.OneDimIntermediateManual.hj J
    let A := h*Real.sqrt h/2
    let P := ∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*vTent h k x
    let N := ∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*vTent h k x
    let Y := Real.sqrt h*(∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),vTent h k x)
    0<A ∧ (0≤P ∧ P≤A) ∧ (0≤N ∧ N≤A) ∧ (0≤Y ∧ Y≤A) := by
    intro J a ha x hx
    classical
    dsimp only
    have hh : 0<Statlib.Imported.OneDimIntermediateManual.hj J := by unfold Statlib.Imported.OneDimIntermediateManual.hj Statlib.Imported.OneDimIntermediateManual.Kj;positivity
    obtain ⟨k,hk,hx0,hx1⟩ := interval_grid_cover (Statlib.Imported.OneDimIntermediateManual.Kj J) (by exact Nat.succ_le_of_lt (by unfold Statlib.Imported.OneDimIntermediateManual.Kj;positivity)) x hx
    have hx0' : (k:ℝ)*Statlib.Imported.OneDimIntermediateManual.hj J≤x := by simpa [Statlib.Imported.OneDimIntermediateManual.hj,div_eq_mul_inv] using hx0
    have hx1' : x≤((k:ℝ)+1)*Statlib.Imported.OneDimIntermediateManual.hj J := by simpa [Statlib.Imported.OneDimIntermediateManual.hj,div_eq_mul_inv] using hx1
    have hv := tent_cell_bounds (Statlib.Imported.OneDimIntermediateManual.hj J) hh k x hx0' hx1'
    have hsa := tent_cell_weighted_sum (Statlib.Imported.OneDimIntermediateManual.Kj J) k hk (Statlib.Imported.OneDimIntermediateManual.hj J) hh (fun k=>Statlib.Imported.OneDimIntermediateManual.relu (a k)) x hx0' hx1'
    have hsn := tent_cell_weighted_sum (Statlib.Imported.OneDimIntermediateManual.Kj J) k hk (Statlib.Imported.OneDimIntermediateManual.hj J) hh (fun k=>Statlib.Imported.OneDimIntermediateManual.relu (-a k)) x hx0' hx1'
    have hs := (tent_cell_sums (Statlib.Imported.OneDimIntermediateManual.Kj J) k hk (Statlib.Imported.OneDimIntermediateManual.hj J) hh a x hx0' hx1').1
    rw [hsa,hsn,hs]
    have hbound := ha k (Finset.mem_range.mpr hk)
    have hplus : Statlib.Imported.OneDimIntermediateManual.relu (a k)≤Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J) :=
      max_le ((le_abs_self _).trans hbound) (Real.sqrt_nonneg _)
    have hminus : Statlib.Imported.OneDimIntermediateManual.relu (-a k)≤Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J) :=
      max_le ((neg_le_abs _).trans hbound) (Real.sqrt_nonneg _)
    have hsqrt : 0<Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J) := Real.sqrt_pos.mpr hh
    refine ⟨by positivity,⟨mul_nonneg (le_max_right ..) hv.1,?_⟩,
      ⟨mul_nonneg (le_max_right ..) hv.1,?_⟩,⟨mul_nonneg hsqrt.le hv.1,?_⟩⟩
    · have hb := mul_le_mul hplus hv.2.1 hv.1 hsqrt.le
      nlinarith
    · have hb := mul_le_mul hminus hv.2.1 hv.1 hsqrt.le
      nlinarith
    · have hb := mul_le_mul_of_nonneg_left hv.2.1 hsqrt.le
      nlinarith
  have binary_depth_bound : ∀ (M : ℕ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2=1 ∧
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd 2 M≤M+8 := by
    intro M
    have hm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2=1 := by
      norm_num [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md,Nat.clog]
    refine ⟨hm,?_⟩
    have hlog : Real.logb 2 (99:ℝ)≤8 := by
      apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<99)).2
      norm_num
    have hc : Int.ceil (Real.logb 2 (99:ℝ))≤8 := Int.ceil_le.mpr hlog
    have hn : (Int.ceil (Real.logb 2 (99:ℝ))).toNat≤8 := by omega
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd
    rw [hm]
    norm_num only [pow_one]
    norm_num at hn ⊢
    omega
  have binary_norm_budget : 4*Real.exp (1/2)*(6*Real.sqrt (2*Real.exp 1))≤24*Real.exp (7/4) := by
    have hsqrt : Real.sqrt 2≤Real.exp (3/4) := by
      apply (Real.sqrt_le_iff).2
      refine ⟨(Real.exp_pos _).le,?_⟩
      have he : Real.exp (3/4)^2=Real.exp (3/2) := by rw [←Real.exp_nat_mul];congr 1;norm_num
      rw [he]
      have h:=Real.add_one_le_exp (3/2)
      linarith
    have hsqe : Real.sqrt (Real.exp 1)=Real.exp (1/2) := by
      have he : Real.exp (1/2)^2=Real.exp 1 := by rw [←Real.exp_nat_mul];congr 1;norm_num
      rw [←he,Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _)]
    have heq : 4*Real.exp (1/2)*(6*Real.sqrt (2*Real.exp 1))=
        24*Real.sqrt 2*Real.exp 1 := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),hsqe]
      have hh : Real.exp (1/2)*Real.exp (1/2)=Real.exp 1 := by rw [←Real.exp_add];norm_num
      calc _ = 24*Real.sqrt 2*(Real.exp (1/2)*Real.exp (1/2)) := by ring
           _ = _ := by rw [hh]
    rw [heq]
    calc
      24*Real.sqrt 2*Real.exp 1≤24*Real.exp (3/4)*Real.exp 1 := by gcongr
      _ = 24*Real.exp (7/4) := by rw [mul_assoc,←Real.exp_add];norm_num
  intro J M hM a ha habs
  classical
  obtain ⟨D,p,U,hinU,iP,iN,iY,hD,hwU,hrU,hvU⟩ := inter_one_double_coefficient_geometry_scan J a ha
  obtain ⟨S,hSd,hSi,hSo,hSrho,hSw,hSv⟩ := inter_one_one_ssnp_cross_transport U
  have hSin : S.dim 0=1 := hSi.trans hinU
  let P : ℝ→ℝ := fun x=>∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x
  let N : ℝ→ℝ := fun x=>∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x
  let V : ℝ→ℝ := fun x=>∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x
  let Y : ℝ→ℝ := fun x=>Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J)*V x
  let A : ℝ := Statlib.Imported.OneDimIntermediateManual.hj J*Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J)/2
  have hh : 0<Statlib.Imported.OneDimIntermediateManual.hj J := by unfold Statlib.Imported.OneDimIntermediateManual.hj Statlib.Imported.OneDimIntermediateManual.Kj;positivity
  have hh1 : Statlib.Imported.OneDimIntermediateManual.hj J≤1 := by
    unfold Statlib.Imported.OneDimIntermediateManual.hj
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.one_le_pow _ _ (by norm_num)))
  have hsqrt : 0<Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J) := Real.sqrt_pos.mpr hh
  have hA : 0<A := by dsimp only [A];positivity
  let jP := Fin.cast hSo.symm iP
  let jN := Fin.cast hSo.symm iN
  let jY := Fin.cast hSo.symm iY
  have hvalues : ∀x∈Set.Icc (0:ℝ) 1,
      S.eval (fun _=>x) jP=P x ∧ S.eval (fun _=>x) jN=N x ∧ S.eval (fun _=>x) jY=Y x := by
    intro x hx
    obtain ⟨hp,hn,hy⟩ := hvU x hx
    exact ⟨(hSv (fun _=>x) iP).trans hp,(hSv (fun _=>x) iN).trans hn,(hSv (fun _=>x) iY).trans hy⟩
  have hSwidth : ∀j,j≤S.depth+1 → S.dim j≤20 := hSw 20 hwU
  have hSbound : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S≤Real.sqrt 2*Real.exp (1/2) := hSrho.trans_le hrU
  obtain ⟨C,b,w,hC,hw,hwsum,hFormula⟩ := inter_one_selected_normalizer (S.dim (S.depth+1)) jP jN jY A hA
  obtain ⟨T,hin,hout,hTd,hTw,hTr,hErr⟩ := zero_generic_product_readout 1 2 2 20 M
    (by norm_num) (by norm_num) hM S hSin hSwidth C b w
  have hmd := (binary_depth_bound M).1
  have hDD := (binary_depth_bound M).2
  refine ⟨T,hin,hout,?_,?_,by simpa using hTw,?_,?_⟩
  · rw [hTd,hSd,hD]
    have hK : 0<Statlib.Imported.OneDimIntermediateManual.Kj J := by unfold Statlib.Imported.OneDimIntermediateManual.Kj;positivity
    omega
  · rw [hTd,hSd,hmd,one_mul,hD]
    omega
  · rw [hmd,pow_one] at hTr
    apply hTr.trans
    calc
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C*(6*Real.sqrt (2*Real.exp 1))*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin 2)=>w j)≤
        (Real.sqrt 2*Real.exp (1/2))*(2/A)*(6*Real.sqrt (2*Real.exp 1))*(Real.sqrt 2*A) := by
          have hC0 : 0≤PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C := norm_nonneg _
          have hw0 : 0≤PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin 2)=>w j) := norm_nonneg _
          gcongr
      _ = 4*Real.exp (1/2)*(6*Real.sqrt (2*Real.exp 1)) := by
        field_simp
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      _ ≤ 24*Real.exp (7/4) := binary_norm_budget
  · intro x hx
    obtain ⟨hp,hn,hy⟩ := hvalues x hx
    obtain ⟨hApos,hP,hN,hY⟩ := scalar_tent_profile_bounds J a habs x hx
    change 0<A at hApos
    change 0≤P x ∧ P x≤A at hP
    change 0≤N x ∧ N x≤A at hN
    change 0≤Y x ∧ Y x≤A at hY
    let z : Fin (2*2)→ℝ := fun t=>(∑q,C t q*S.eval (fun _=>x) q)+b t
    have hform := hFormula (S.eval (fun _=>x))
    have hz : z=![P x/A,1-Y x/(2*A),N x/A,1-Y x/(2*A)] := by
      dsimp only [z]
      rw [hform.1,hp,hn,hy]
    have hzrange : ∀t : Fin (2*2),z t∈Set.Icc (0:ℝ) 1 := by
      intro t
      rw [hz]
      have hPr : P x/A∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg hP.1 hA.le,(div_le_one hA).2 hP.2⟩
      have hNr : N x/A∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg hN.1 hA.le,(div_le_one hA).2 hN.2⟩
      have hYr : 1-Y x/(2*A)∈Set.Icc (0:ℝ) 1 := by
        have hd : 0≤Y x/(2*A) := div_nonneg hY.1 (by positivity)
        have hu : Y x/(2*A)≤1 := (div_le_one (by positivity : (0:ℝ)<2*A)).2 (by linarith [hY.2])
        constructor <;> linarith
      fin_cases t
      · simpa using hPr
      · simpa using hYr
      · simpa using hNr
      · simpa using hYr
    have he := hErr (fun _ : Fin 1=>x) hzrange
    dsimp only at he
    have htarget : (∑cop : Fin 2,w cop*∏j : Fin 2,z (finProdFinEquiv (cop,j)))=
        (P x-N x)*(1-V x/(Statlib.Imported.OneDimIntermediateManual.hj J)) := by
      have hf := hform.2
      change (∑cop : Fin 2,w cop*∏j : Fin 2,z (finProdFinEquiv (cop,j)))=_ at hf
      rw [hf,hp,hn,hy]
      dsimp only [Y,A]
      congr 2
      field_simp
      <;> ring
    change |T.eval (fun _=>x) (Fin.cast hout.symm 0)-
      (∑cop : Fin 2,w cop*∏j : Fin 2,z (finProdFinEquiv (cop,j)))|≤_ at he
    rw [htarget,hwsum,hmd,pow_one] at he
    apply he.trans
    have hsqrt1 : Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J)≤1 := (Real.sqrt_le_one).2 hh1
    dsimp only [A]
    have heps : 0≤(2:ℝ)^(-(2*(M:ℤ))) := by positivity
    have hb := mul_le_mul_of_nonneg_right hsqrt1 (mul_nonneg hh.le heps)
    nlinarith
  /- @proof-region region.native.InterOne.ScanProduct end -/
end
end Statlib.Imported

