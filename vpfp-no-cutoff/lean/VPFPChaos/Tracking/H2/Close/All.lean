module

public import VPFPChaos.Tracking.H2.Close.AsmC3
public import VPFPChaos.Tracking.H2.Close.AsmTime
public import VPFPChaos.Tracking.H2.Close.AsmHk
public import VPFPChaos.Tracking.H2.Close.AsmRate2
public import VPFPChaos.Tracking.H2.Close.AsmTransfer
public import VPFPChaos.Tracking.H2.Close.DynTimeSurv
public import VPFPChaos.Tracking.H2.Identity
public import VPFPChaos.Tracking.H2.Close.FinF6
public import VPFPChaos.Tracking.F1.InitFacts
public import VPFPChaos.Tracking.X2.X2EnergyCut

/-!
# Assembly of `trkH2All` (Asm6)

Final assembly of the H2 weak forward inequality from the support lemmas `trkH2a_*`
and the interval inequality `trkH2f_main` (FinF6).
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The H2 weak forward inequality `trkH2All`. -/
theorem trkH2_all : VPFPChaos.Tracking.Interface.trkH2All := by
  intro T C0 m κ hT hm hκ φ hφ b M0 hb hM0 L0 hL0 N ν hN hIn fIn W E γ C₀' hC₀ hRef
    n hn1 hn2 Z hZ t ht u Gfun mfun hB k hk α hα ψ hψ hψc hψ0 s r hs hsr hrt htT
  rcases eq_or_lt_of_le hsr with rfl | hlt
  · simp
  · have hrpos : 0 < r := lt_of_le_of_lt hs hlt
    have htpos : 0 < t := lt_of_lt_of_le hrpos hrt
    have hN0 : 0 < N := by omega
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    haveI hIS : IsProbabilityMeasure (initialMeasure fIn) :=
      VPFPChaos.Tracking.F1.trkF1_initialMeasure_isProb hRef.mass
    have hEb : ∀ x ∈ Icc (0 : ℝ) t, ∀ y : Pos, ‖E x y‖ ≤ C0 := fun x hx y =>
      hRef.field_le x ⟨hx.1, hx.2.trans htT⟩ y
    have hν : 0 < ν :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hNr _) (Real.exp_pos _)) hIn.1
    obtain ⟨K, hK⟩ := VPFPChaos.Tracking.X2.trkX2_isC3b_of_compactSupport hψ hψc
    have hnpos : 0 < n := by
      have hx3 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
        norm_num
      have hx0 : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNr.le _
      have hx1 : 1 < (N : ℝ) ^ (1 / 3 : ℝ) := by
        by_contra hcon
        push_neg at hcon
        have h2 : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ 1 := by
          nlinarith [mul_le_mul hcon hcon hx0 zero_le_one]
        have h3 : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ 1 := by
          nlinarith [mul_le_mul h2 hcon hx0 zero_le_one]
        nlinarith [hx3, h3]
      have hxa : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := by linarith
      have hxb : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) - 1 := by linarith
      have hxc : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) + 1 := by linarith
      have hpos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) - 1)
          * ((N : ℝ) ^ (1 / 3 : ℝ) + 1) :=
        mul_pos (mul_pos hxa hxb) hxc
      have hnr : (0 : ℝ) < n := by nlinarith [hpos, hx3, hn1]
      exact_mod_cast hnr
    exact trkH2f_main hφ hN hRef.E_smooth hN0 hnpos hν hT.le fIn W hRef.wiener Z hZ htT htpos hB hk
      hψ hψc hψ0 hK hEb hs hsr hrt

end VPFPChaos.Tracking.H2.Close
