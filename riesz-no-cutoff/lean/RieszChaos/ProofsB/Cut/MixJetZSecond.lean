module

public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetN4Uniform
public import RieszChaos.ProofsB.Cut.MixJetZChord
public import RieszChaos.ProofsB.Mid.MidPhysicalData

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory

set_option maxHeartbeats 740000 in
theorem cut_mix_Z_second (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α) :
    UniformShellTimeStarBound K D.T
      (fun z N s=>midRawL2 (D.F N) s (cut_mix_Z (N:=N) D (sc z) s))
      (fun z N=>(sc z).L N*midU (sc z) N) := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := cut_mix_N4_uniform D hm ha hα2 hsc hdα hη
  obtain ⟨Cg,hCg,HG⟩ := (cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα).1 η hη
  obtain ⟨_,_,HGm⟩ := (cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα).2.1 false η hη
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,HG,HGm,Hh,Hhsmall,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,
    eventually_ge_atTop (2:ℕ)] with N hN4 hg hgm hh hsmall hrh hp hb hN z hz s hs
  let a := sc z
  obtain ⟨hr,_,_,_,_,_,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  have hh1 : a.h N≤1 := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  have hs' := profileTimeInterval_subset hs
  have hn : 1≤N := by omega
  let p := cut_mix_p D (a.h N) (a.r N) N s
  let A := midAClamped D.α D.T D.χ (a.c N) (a.B N) (a.nu N) (a.L N) (D.F N) D.flow.Φ s
  have hAe : A=n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ :=
    cut_mix_A_eq D hm hn hc hcB hν hL.le hL1 hs
  let R := C*(N:ℝ)^η*a.L N*midU a N
  have hU : 0 ≤ midU a N := by simp only [midU,midG,midC2,midM2,midM1,midD]; positivity
  have hR : 0≤R := by unfold R; positivity
  let w : ℝ→ℝ := fun u=>1-u/a.L N
  have hwm : Measurable w := (continuous_const.sub (continuous_id.div_const _)).measurable
  have hwb (u : ℝ) (hu : u∈Icc 0 (a.L N)) : |w u|≤1 := by
    have h0 := div_nonneg hu.1 hL.le
    have h1 := (div_le_one hL).mpr hu.2
    dsimp [w]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have H := cut_mix_Z_of_chord D hm ha hN hr (hrh z hz) hh1 hc hcB hν hL hL1 hs
    (hgm z hz s hs).1 (hg z hz s hs).1 R hR (by
      intro lam hlam
      have H := hN4 z hz s hs w hwm hwb lam hlam
      change midRawL2 (D.F N) s (fun X : Config N =>
        ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midPrimitiveG p
          ((X i).1,(X i).2+(lam/(N:ℝ))•A (X i) (X k)) (X j) (A (X i) (X k))))≤R
      rw [hAe]
      exact H)
  have hfixed : midRawL2 (D.F N) s (cut_mix_Z (N:=N) D a s)≤R := by
    unfold cut_mix_Z midRawCorrection
    dsimp only
    rw [micClamp_of_mem hs']
    exact H
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by unfold midRawL2; positivity),abs_of_nonneg (mul_nonneg hL.le hU),← mul_assoc]
  exact hfixed

end RieszChaos.ProofsB
