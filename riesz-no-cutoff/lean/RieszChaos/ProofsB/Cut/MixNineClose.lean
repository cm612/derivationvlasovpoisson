module

public import RieszChaos.ProofsB.Cut.MixNineResidual
public import RieszChaos.ProofsB.Cut.MixNinePFirst
public import RieszChaos.ProofsB.Cut.MixJetBSecond
public import RieszChaos.ProofsB.Cut.MixJetWSecond
public import RieszChaos.ProofsB.Cut.MixJetZSecond
public import RieszChaos.ProofsB.Cut.MixJetPTailCutoff
public import RieszChaos.ProofsB.Cut.NineMixture
public import RieszChaos.ProofsB.Cut.MixDAMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory

set_option maxHeartbeats 720000 in
theorem cut_nine_subcritical_of_parts
    (hparts : cut_forest_mixture (fun D=>D.row=scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → ∀ m,cut_mix_shift_part D cut_sub_midpoint_interval expScalesSubcritical m)) :
    cut_nine_subcritical := by
  intro D hm ha hrow hα
  have hα2 : D.α≤2 := hα.trans (by norm_num [maxSubcriticalAlpha])
  let q := shellMidScaleDataSubcritical
  have hd : ∀ z∈cut_sub_midpoint_interval,(expScalesSubcritical z).d≤2-D.α := by
    intro z hz
    change 73/1000≤2-D.α
    unfold maxSubcriticalAlpha at hα
    linarith
  let P (z : ℝ) (N : ℕ) := midPhysicalP (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (expScalesSubcritical z)
  let Z (z : ℝ) (N : ℕ) := midPhysicalZ (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (expScalesSubcritical z)
  let W (z : ℝ) (N : ℕ) := midPhysicalW (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (expScalesSubcritical z)
  obtain ⟨Hfixed,Hres⟩ := cut_mix_nine_residual D hm ha hα2 (cut_DA_impulse_meas D hm) q hd
    (cut_sub_mix_e1_subcritical D hm ha hα) (hparts D hm ha hrow hα)
  refine ⟨P,Z,W,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · filter_upwards [Hfixed,mid_physical_scales_eventually q,q.r_le_h,eventually_ge_atTop (2:ℕ)]
      with N hf hs hrh hn z hz
    obtain ⟨R,F,B⟩ := cut_sub_mix_fixed D hm ha hn (expScalesSubcritical z) (hs z hz) (hrh z hz) (hf z hz)
    exact ⟨R.smoothP,R.smoothZ,F,fun s hs=>⟨(B s hs).1.aestronglyMeasurable,(B s hs).2⟩⟩
  · exact cut_mix_B_second D hm ha q hd
  · exact cut_mix_W_second D hm ha hα2 q hd
  · exact cut_mix_Z_second D hm ha hα2 q hd
  · exact cut_mix_P_tail_cutoff D hm ha hα2 q hd
  · exact Hres

set_option maxHeartbeats 740000 in
theorem cut_nine_mixture_of_parts
    (hparts : cut_forest_mixture (fun D=>D.α=2 → D.row=scalesRowCoulomb →
      ∀ m,cut_mix_shift_part D cut_coul_midpoint_window expScalesCoulomb m)) :
    cut_nine_mixture := by
  intro D hm ha hα hrow
  let q := shellMidScaleDataCoulomb
  have hd : ∀ z∈cut_coul_midpoint_window,(expScalesCoulomb z).d≤2-D.α := by
    intro z hz
    change 0≤2-D.α
    rw [hα]
    norm_num
  let U (z : ℝ) (N : ℕ) := shellSymmetrisedKernel D.α D.χ ((expScalesCoulomb z).r N) (D.F N)
  have hU : cut_nine_shell D=U := by unfold cut_nine_shell U; rw [hα]
  let P (z : ℝ) (N : ℕ) := midPhysicalP (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (expScalesCoulomb z)
  let Z (z : ℝ) (N : ℕ) := midPhysicalZ (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (expScalesCoulomb z)
  let W (z : ℝ) (N : ℕ) := midPhysicalW (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (expScalesCoulomb z)
  obtain ⟨Hfixed,Hres⟩ := cut_mix_nine_residual D hm ha hα.le (cut_DA_impulse_meas D hm) q hd
    (cut_sub_mix_e1_coulomb D hm ha hα) (hparts D hm ha hα hrow)
  rw [hU]
  refine ⟨?_,P,Z,W,⟨?_,?_,?_,?_,?_,?_⟩,cut_mix_nine_P_first D hm ha hα.le q hd⟩
  · intro z hz N s hs
    by_cases hn : 2≤N
    · have hr : 0<(expScalesCoulomb z).r N := by
        have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
        simp only [expScalesCoulomb,expScales,lengthScale]
        positivity
      exact (cut_sub_mix_source_integrable D hm ha hn hr hs).2.1
    · have hn' : N≤1 := by omega
      have hzero : cut_nine_B U z N s = (0 : Config N→ℝ) := by
        funext X
        exact pairKernelAverage_of_le_one hn' (U z N s) X
      rw [hzero]
      exact integrable_zero (Config N) ℝ (productLaw (D.F N) s N)
  · filter_upwards [Hfixed,mid_physical_scales_eventually q,q.r_le_h,eventually_ge_atTop (2:ℕ)]
      with N hf hs hrh hn z hz
    obtain ⟨R,F,B⟩ := cut_sub_mix_fixed D hm ha hn (expScalesCoulomb z) (hs z hz) (hrh z hz) (hf z hz)
    have F' : cut_nine_fixed D.T (D.F N) (U z N) (D.S N) (P z N) (Z z N) (W z N) :=
      ⟨F.symP,F.symZ,F.measP,F.measZ,F.tdP,F.tdZ,F.intP,F.intZ,F.intZ2,F.measW,F.intW2,F.intE₁,F.intE₂⟩
    exact ⟨R.smoothP,R.smoothZ,F',fun s hs=>⟨(B s hs).1.aestronglyMeasurable,(B s hs).2⟩⟩
  · exact cut_mix_B_second D hm ha q hd
  · exact cut_mix_W_second D hm ha hα.le q hd
  · exact cut_mix_Z_second D hm ha hα.le q hd
  · exact cut_mix_P_tail_cutoff D hm ha hα.le q hd
  · exact Hres

end RieszChaos.ProofsB
