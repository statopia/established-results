import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Seeded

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
theorem inter_one_normalized_coefficient_scan : ∀ (J : ℕ) (C A : ℝ) (hC : 1≤C) (hA : 0<A)
    (c : ℕ→ℝ) (hc : ∀k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J), |c k|≤A)
    (hmesh : A^2≤C^2*(Statlib.Imported.OneDimIntermediateManual.hj J)^3),
    ∃ (p : ℕ→ℕ) (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation (0+2*Statlib.Imported.OneDimIntermediateManual.Kj J) p)
      (hin : p 0=1) (hout : p (0+2*Statlib.Imported.OneDimIntermediateManual.Kj J+1)=4),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width (0+2*Statlib.Imported.OneDimIntermediateManual.Kj J) p≤10 ∧ 0<PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T≤Real.exp (1/2) ∧
      ∀x∈Set.Icc (0:ℝ) 1,
        let y := fun i : Fin 4=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun _=>x) (Fin.cast hout.symm i)
        y 0=0 ∧ y 3=x ∧
        (0≤(2*C/A)*y 1 ∧ (2*C/A)*y 1≤1) ∧
        (0≤(2*C/A)*y 2 ∧ (2*C/A)*y 2≤1) ∧
        (2*C/A)*y 1-(2*C/A)*y 2=
          (2/(Statlib.Imported.OneDimIntermediateManual.hj J*A))*(∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J), c k*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x) := by
  /- @proof-region region.native.InterOne.NormalizedCoefficientScan begin -/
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
  intro J C A hC hA c hc hmesh
  classical
  have hCp : 0<C := by linarith
  have hh : 0<Statlib.Imported.OneDimIntermediateManual.hj J := by unfold Statlib.Imported.OneDimIntermediateManual.hj Statlib.Imported.OneDimIntermediateManual.Kj;positivity
  have hK : (0:ℝ)<(Statlib.Imported.OneDimIntermediateManual.Kj J:ℝ) := by unfold Statlib.Imported.OneDimIntermediateManual.Kj;positivity
  have hKh : (Statlib.Imported.OneDimIntermediateManual.Kj J:ℝ)*Statlib.Imported.OneDimIntermediateManual.hj J=1 := by unfold Statlib.Imported.OneDimIntermediateManual.hj;field_simp
  let a : ℕ→ℝ := fun k=>c k/(C*Statlib.Imported.OneDimIntermediateManual.hj J)
  have haabs : ∀k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J), |a k|≤A/(C*Statlib.Imported.OneDimIntermediateManual.hj J) := by
    intro k hk
    dsimp only [a]
    rw [abs_div,abs_of_pos (mul_pos hCp hh)]
    exact (div_le_div_iff_of_pos_right (mul_pos hCp hh)).2 (hc k hk)
  have hascale : (A/(C*Statlib.Imported.OneDimIntermediateManual.hj J))^2≤Statlib.Imported.OneDimIntermediateManual.hj J := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(C*Statlib.Imported.OneDimIntermediateManual.hj J)^2)).2
    nlinarith [hmesh]
  have ha : ∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(a k)^2≤1 := by
    calc
      (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(a k)^2)≤∑_k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.hj J := by
        apply Finset.sum_le_sum
        intro k hk
        have hsq := sq_le_sq₀ (abs_nonneg (a k)) (by positivity : (0:ℝ)≤A/(C*Statlib.Imported.OneDimIntermediateManual.hj J)) |>.2 (haabs k hk)
        rw [sq_abs] at hsq
        exact hsq.trans hascale
      _=1 := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];exact hKh
  obtain ⟨p,T,hin,hout,hw,hpos,hr,hv⟩ := Statlib.Imported.inter_one_seeded_coefficient_scan J a ha
  refine ⟨p,T,hin,hout,hw,hpos,hr,?_⟩
  intro x hx
  dsimp only
  have hy : ∀i : Fin 4, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun _=>x) (Fin.cast hout.symm i) =
      Statlib.Imported.OneDimIntermediateManual.vec4 0 (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)
        (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x) x i := fun i=>congrFun (hv x hx) i
  simp only [hy,Statlib.Imported.OneDimIntermediateManual.vec4]
  obtain ⟨k,hk,hx0,hx1⟩ := interval_grid_cover (Statlib.Imported.OneDimIntermediateManual.Kj J) (by unfold Statlib.Imported.OneDimIntermediateManual.Kj;exact Nat.one_le_pow _ _ (by norm_num)) x hx
  have hx0' : (k:ℝ)*Statlib.Imported.OneDimIntermediateManual.hj J≤x := by simpa [Statlib.Imported.OneDimIntermediateManual.hj,div_eq_mul_inv] using hx0
  have hx1' : x≤((k:ℝ)+1)*Statlib.Imported.OneDimIntermediateManual.hj J := by simpa [Statlib.Imported.OneDimIntermediateManual.hj,div_eq_mul_inv] using hx1
  have ht := tent_cell_bounds (Statlib.Imported.OneDimIntermediateManual.hj J) hh k x hx0' hx1'
  have hsum : ∀b : ℕ→ℝ,(∑j∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),b j*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) j x)=b k*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x := by
    intro b
    apply Finset.sum_eq_single k
    · intro j hmemj hjk
      rw [tent_outside_cell (Statlib.Imported.OneDimIntermediateManual.hj J) hh k j hjk x hx0' hx1',mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hk))
  rw [hsum,hsum,hsum]
  have hab := haabs k (Finset.mem_range.mpr hk)
  have hp : Statlib.Imported.OneDimIntermediateManual.relu (a k)≤A/(C*Statlib.Imported.OneDimIntermediateManual.hj J) := max_le ((le_abs_self _).trans hab) (by positivity)
  have hn : Statlib.Imported.OneDimIntermediateManual.relu (-a k)≤A/(C*Statlib.Imported.OneDimIntermediateManual.hj J) := max_le ((neg_le_abs _).trans hab) (by positivity)
  have hp0 : 0≤Statlib.Imported.OneDimIntermediateManual.relu (a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x := mul_nonneg (le_max_right ..) ht.1
  have hn0 : 0≤Statlib.Imported.OneDimIntermediateManual.relu (-a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x := mul_nonneg (le_max_right ..) ht.1
  have hs : 0≤2*C/A := by positivity
  have hub : (2*C/A)*(A/(C*Statlib.Imported.OneDimIntermediateManual.hj J)*(Statlib.Imported.OneDimIntermediateManual.hj J/2))=1 := by field_simp <;> ring
  have hp1 : (2*C/A)*(Statlib.Imported.OneDimIntermediateManual.relu (a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)≤1 := by
    rw [←hub]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp ht.2.1 ht.1 (by positivity)) hs
  have hn1 : (2*C/A)*(Statlib.Imported.OneDimIntermediateManual.relu (-a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)≤1 := by
    rw [←hub]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hn ht.2.1 ht.1 (by positivity)) hs
  refine ⟨rfl,rfl,⟨mul_nonneg hs hp0,hp1⟩,⟨mul_nonneg hs hn0,hn1⟩,?_⟩
  have hpn : Statlib.Imported.OneDimIntermediateManual.relu (a k)-Statlib.Imported.OneDimIntermediateManual.relu (-a k)=a k := by
    unfold Statlib.Imported.OneDimIntermediateManual.relu
    rcases le_total (a k) 0 with ha | ha
    · rw [max_eq_right ha,max_eq_left (by linarith)];ring
    · rw [max_eq_left ha,max_eq_right (by linarith)];ring
  change (2*C/A)*(Statlib.Imported.OneDimIntermediateManual.relu (a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)-(2*C/A)*(Statlib.Imported.OneDimIntermediateManual.relu (-a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)=_
  rw [←mul_sub,←sub_mul,hpn]
  dsimp only [a]
  field_simp
  <;> ring
  /- @proof-region region.native.InterOne.NormalizedCoefficientScan end -/
end
end Statlib.Imported

