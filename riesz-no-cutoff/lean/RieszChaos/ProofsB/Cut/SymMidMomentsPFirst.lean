module

public import RieszChaos.ProofsB.Cut.SymMidMomentsRow
public import RieszChaos.ProofsB.Cut.SymMidMomentsL2
public import RieszChaos.ProofsB.Cut.SymMidJetsPrimitive
public import RieszChaos.ProofsB.Cut.SymRegDefs
public import RieszChaos.ProofsB.Mid.MidPFirst
public import RieszChaos.ProofsB.Mid.MidL1Assembly
public import RieszChaos.ProofsB.Mid.MidPhysicalData

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 CoulombCutoff Set MeasureTheory Filter
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 740000 in
theorem cut_sym_P_first (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-(2:ℝ))
    (hcenter : ∀ N : ℕ,∀ {r h s : ℝ},0<r→0<h→s∈profileTimeInterval D.T→
      IsSeparatelyCentred (vlasovMeasure D.g s) (cut_sym_p D R N r h s)) :
    UniformShellTimeStarBound K D.T
      (fun z N s=>configL1Norm D.g s (cut_sym_raw_P D R (N:=N) (sc z) s))
      (fun z N=>Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := cut_sym_primitive_row D R H hsc hdα hη
  obtain ⟨_,_,HG⟩ := cut_sym_primitive_jets D R H hη
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,HG,Hh,Hhsmall,hsc.positive_lengths,hsc.r_le_h] with N hc hg hh hsmall hp hrh z hz s hs
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,_,_⟩ := hp z hz
  have hh1 : a.h N≤1 := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  let μ := vlasovMeasure D.g s
  let _ : IsProbabilityMeasure μ := H.base.isProbabilityMeasure_vlasovMeasure H.frame (profileTimeInterval_subset hs)
  let _ : IsProbabilityMeasure (productLaw D.g s N) :=
    isProbabilityMeasure_productLaw (H.base.isProbabilityMeasure_vlasovMeasure H.frame (profileTimeInterval_subset hs))
  let p := cut_sym_p D R N (a.r N) (a.h N) s
  let P₁ := C*(N:ℝ)^η*(Real.sqrt (a.h N)*a.r N^a.d)
  have hP₁ : 0≤P₁ := by unfold P₁; positivity
  obtain ⟨hpm,⟨Q,hQ,hb⟩,_⟩ := hg _ _ s hr (hrh z hz) hh1 hs
  have hpb (i j : Phase) : |p i j|≤Q := (hb i j).1
  have hR := cut_sym_P_row_L2_real μ p hpm hQ hP₁ hpb (hc z hz s hs)
  have hcent := hcenter N hr hhpos (profileTimeInterval_subset hs)
  have hI : Integrable (fun q : Phase×Phase=>p q.1 q.2^2) (μ.prod μ) :=
    (integrable_const (Q^2)).mono' (hpm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpb q.1 q.2) 2)
  have hprod : (∫ q : Phase×Phase,p q.1 q.2^2 ∂(μ.prod μ))≤P₁^2 := by
    rw [integral_prod _ hI]
    exact (integral_mono (hI.integral_prod_left) (integrable_const _) hR).trans_eq (by simp)
  let V (X : Config N) := pairKernelAverage p X
  have hV : cut_sym_raw_P D R (N:=N) a s=V := by
    unfold cut_sym_raw_P mshPClamp
    rw [indc_micClamp_of_mem hs]
    rfl
  have hVm := indc_pairAvg_memLp (N:=N) μ p hpm hI
  have hVI := (memLp_two_iff_integrable_sq hVm.aestronglyMeasurable).mp hVm
  have hsq := (inda_A0 (N:=N) μ p hpm hI hcent.2 hcent.1).trans hprod
  have HH := (mid_real_L1_le_L2 V hVm.aestronglyMeasurable hVI).2.trans
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hP₁))
  have hnorm : 0≤configL1Norm D.g s V := integral_nonneg (fun _=>abs_nonneg _)
  rw [hV,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hnorm,abs_of_nonneg (by positivity)]
  exact HH

end RieszChaos.ProofsB
