module

public import RieszChaos.ProofsB.Cut.SymMidMomentsWFixed
public import RieszChaos.ProofsB.Cut.SymMidJetsCanonical
public import RieszChaos.ProofsB.Cut.SymRegDefs
public import RieszChaos.ProofsB.Cut.SymMidMomentsRow
public import RieszChaos.ProofsB.N2.N2Scales

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 740000 in
theorem cut_sym_W_second (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hd : ∀ z∈K,(sc z).d=0)
    (hcenter : ∀ N : ℕ,∀ {r h s : ℝ},0<r→0<h→s∈profileTimeInterval D.T→
      IsSeparatelyCentred (vlasovMeasure D.g s) (cut_sym_p D R N r h s)) :
    UniformShellTimeStarBound K D.T
      (fun z N s=>midRawL2 D.g s (cut_sym_raw_W D R (N:=N) (sc z) s))
      (fun z N=>midTNormScale (sc z) N) := by
  intro η hη
  let ε := η/2
  have hε : 0<ε := half_pos hη
  have hdα : ∀ z∈K,(sc z).d≤2-(2:ℝ) := by intro z hz; rw [hd z hz]; norm_num
  obtain ⟨C₁,C₂,hC₁,hC₂,Hfix⟩ := cut_sym_W_fixed (α:=2) (d:=0)
    ⟨by norm_num,by norm_num⟩ le_rfl le_rfl (by norm_num) (by norm_num) H.base H.frame D.hχ
  obtain ⟨Cp,hCp,HP⟩ := cut_sym_primitive_row D R H hsc hdα hε
  obtain ⟨_,_,HJ⟩ := cut_sym_primitive_jets D R H hε
  obtain ⟨Cg,hCg,HG⟩ := cut_sym_M3_base_of_moments hsc D R H hdα ε hε
  obtain ⟨_,_,HGm⟩ := cut_sym_M3_marked_of_moments hsc D R H hdα false ε hε
  obtain ⟨Cj,hCj,HCj⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  let C := C₁*(Cj+1)*Cp+Cg*C₂
  have hC : 0≤C := by unfold C; positivity
  refine ⟨Real.sqrt 240*C,by positivity,?_⟩
  filter_upwards [HP,HJ,HG,HGm,HCj,mid_physical_scales_eventually hsc,hsc.r_le_h,
    shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N hp hj hg hgm hcj hscl hrh hb hn z hz s hs
  let a := sc z
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hscl z hz
  obtain ⟨hB,_,_,_,_,hBL,_,hν1,_⟩ := hb z hz
  have hB1 := hBL.trans hL1
  let P := Cp*(N:ℝ)^ε*(Real.sqrt (a.h N)*a.r N^a.d)
  let G := Cg*(N:ℝ)^ε*midG a N
  have hP : 0≤P := by unfold P; positivity
  have hG : 0≤G := by unfold G midG; positivity
  let p := cut_sym_p D R N (a.r N) (a.h N) s
  let T := C₁*(shellJ (a.B N) (a.c N)+1:ℕ)*P+
    G*C₂*(a.c N)^(-(1:ℝ)/2+0)/Real.sqrt N
  have hT : 0≤T := by unfold T; positivity
  have Hf := Hfix s hs _ _ _ hc hcB hB1 hν hν1 N hn p _ _
    (hj _ _ s hr (hrh z hz) hh1 hs) (hcenter N hr hh (profileTimeInterval_subset hs))
    (hgm z hz s hs).1 P G hP hG (hg z hz s hs).2.2.2.1 (hp z hz s hs)
  have hW : midRawL2 D.g s (cut_sym_raw_W D R (N:=N) a s)≤Real.sqrt 240*T := by
    unfold midRawL2 cut_sym_raw_W midRetainedTerm productLaw
    simp only [neg_sq]
    refine (Real.sqrt_le_sqrt (show _≤240*T^2 from Hf)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hT]
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn
  have hn0 : 0<(N:ℝ) := by linarith
  have hnε : 1≤(N:ℝ)^ε := Real.one_le_rpow hn1 hε.le
  have hNp : (N:ℝ)^ε≤(N:ℝ)^η := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold ε; linarith)
  have hNp₂ : ((N:ℝ)^ε)^2=(N:ℝ)^η := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    congr 1
    unfold ε
    norm_num
  have hJ' : ((shellJ (a.B N) (a.c N)+1:ℕ):ℝ)≤(Cj+1)*(N:ℝ)^ε := by
    have H := hcj z hz
    push_cast
    nlinarith
  have hdz : a.d=0 := hd z hz
  have hTnorm : 0 ≤ midTNormScale a N := by unfold midTNormScale midSourceT midG; positivity
  have hBound : T≤C*(N:ℝ)^η*midTNormScale a N := by
    unfold T P G midTNormScale midSourceT C
    rw [show -(1:ℝ)/2+0=-(1:ℝ)/2+a.d by rw [hdz]]
    calc
      _ ≤ C₁*((Cj+1)*(N:ℝ)^ε)*(Cp*(N:ℝ)^ε*(Real.sqrt (a.h N)*a.r N^a.d))+
          (Cg*(N:ℝ)^η*midG a N)*C₂*(a.c N)^(-(1:ℝ)/2+a.d)/Real.sqrt N := by
        have H := hJ'
        gcongr <;> try (unfold midG; positivity)
      _ = (C₁*(Cj+1)*Cp)*((N:ℝ)^ε)^2*(Real.sqrt (a.h N)*a.r N^a.d)+
          (Cg*C₂)*(N:ℝ)^η*(midG a N*(a.c N)^(-(1:ℝ)/2+a.d)/Real.sqrt N) := by ring
      _ ≤ (C₁*(Cj+1)*Cp+Cg*C₂)*(N:ℝ)^η*(Real.sqrt (a.h N)*a.r N^a.d)+
          (C₁*(Cj+1)*Cp+Cg*C₂)*(N:ℝ)^η*(midG a N*(a.c N)^(-(1:ℝ)/2+a.d)/Real.sqrt N) := by
        rw [hNp₂]
        refine add_le_add ?_ ?_
        · gcongr
          exact le_add_of_nonneg_right (mul_nonneg hCg hC₂)
        · have hg0 : 0 ≤ midG a N := by unfold midG; positivity
          gcongr <;> try (unfold midG; positivity)
          exact le_add_of_nonneg_left (by positivity)
      _ = _ := by
        rw [show (N:ℝ)^(-(1:ℝ)/2)=(Real.sqrt (N:ℝ))⁻¹ by
          rw [show -(1:ℝ)/2=-(1/2) by ring,Real.rpow_neg hn0.le,Real.sqrt_eq_rpow]]
        ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by unfold midRawL2; positivity),abs_of_nonneg hTnorm]
  exact hW.trans ((mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)).trans_eq (by ring))

end RieszChaos.ProofsB
