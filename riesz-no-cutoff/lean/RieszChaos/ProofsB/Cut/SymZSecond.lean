module

public import RieszChaos.ProofsB.Cut.SymN4Uniform
public import RieszChaos.ProofsB.Cut.SymZChord
public import RieszChaos.ProofsB.Cut.SymRegDefs

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory CoulombCutoff
open scoped ENNReal

set_option maxHeartbeats 740000 in
theorem cut_sym_Z_second_of_rows (D : CutTrial) (R₀ : ℕ → ℝ) (hsy : cut_sym_data D R₀)
    (hfixed : cut_sym_fixed D R₀)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z ∈ K,(sc z).d ≤ 0)
    (hbaseRows : cut_sym_M3_base_rows (K := K) sc D R₀)
    (hprow : ∀ η > (0:ℝ), ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
        rowNorm (vlasovMeasure D.g s) (cut_sym_p D R₀ N ((sc z).r N) ((sc z).h N) s)
          ≤ ENNReal.ofReal (C*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*((sc z).r N)^(sc z).d))) :
    UniformShellTimeStarBound K D.T
      (fun z N s=>midRawL2 D.g s (cut_sym_raw_Z D R₀ (N:=N) (sc z) s))
      (fun z N=>(sc z).L N*midU (sc z) N) := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := cut_sym_N4_uniform D R₀ hsy hfixed hsc hdα hbaseRows hprow hη
  obtain ⟨Cg,hCg,HG⟩ := hbaseRows η hη
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,HG,Hh,Hhsmall,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,
    eventually_ge_atTop (2:ℕ)] with N hN4 hg hh hsmall hrh hp hb hN z hz s hs
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,_,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  have hh1 : a.h N≤1 := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  have hs' := profileTimeInterval_subset hs
  have hn : 1≤N := by omega
  let p := cut_sym_p D R₀ N (a.r N) (a.h N) s
  let A := midAClamped 2 D.T D.χ (a.c N) (a.B N) (a.nu N) (a.L N) D.g D.flow.Φ s
  have hAe : A=n2A 2 D.g D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ :=
    funext₂ (mid_A_clamped_eq_N2 (by norm_num : (1:ℝ)<2) hsy.base hsy.frame D.hχ hc hcB hν hL hL1 hs)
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
  have H := cut_sym_Z_of_chord D R₀ hsy hfixed hN hr hhpos hh1 hc hcB hν hL hL1 hs
    (hg z hz s hs).1 R hR (by
      intro lam hlam
      have H := hN4 z hz s hs w hwm hwb (Or.inl rfl) lam hlam
      change midRawL2 D.g s (fun X : Config N =>
        ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midPrimitiveG p
          ((X i).1,(X i).2+(lam/(N:ℝ))•A (X i) (X k)) (X j) (A (X i) (X k))))≤R
      rw [hAe]
      exact H)
  have hbound : midRawL2 D.g s (cut_sym_raw_Z D R₀ (N:=N) a s)≤R := by
    unfold cut_sym_raw_Z midRawCorrection
    dsimp only
    rw [micClamp_of_mem hs']
    exact H
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by unfold midRawL2; positivity),abs_of_nonneg (mul_nonneg hL.le hU),← mul_assoc]
  exact hbound

end RieszChaos.ProofsB
