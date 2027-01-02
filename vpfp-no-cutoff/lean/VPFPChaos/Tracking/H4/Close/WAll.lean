module

public import VPFPChaos.Tracking.H4.Close.WBr4
public import VPFPChaos.Tracking.H4.Close.WWt
public import VPFPChaos.Tracking.H4.Close.WDr

/-!
# H4 weight: the weight claim

Assembly of `trkH4c_WeightClaim` from the regularity, positivity, drift bound and
bracket bound of the regularised weight `w = exp(q λ 𝔥_R) 𝒲`.
The constant is `C = C0² + m²(1+64 lam0 T)²/(4 lam0²) + 1`.

Main declaration: `trkH4w_weightClaim`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface

/-- The regularised weight satisfies the weight claim. -/
theorem trkH4w_weightClaim : trkH4c_WeightClaim := by
  intro T C0 m lam0 hT hC0 hm hl φ hφ
  refine ⟨C0 ^ 2 + m ^ 2 * (1 + 64 * lam0 * T) ^ 2 / (4 * lam0 ^ 2) + 1, by positivity, ?_⟩
  intro N hN E hE hElip q hq k
  obtain ⟨⟨M, hM⟩, ⟨L, hL⟩⟩ := trkH4w_AR_bdd_lip hφ hN
  refine ⟨trkH4w_wR_contDiff φ hφ m N hN q lam0 hl k, ?_, ?_, ?_, ?_⟩
  · intro s z
    rw [trkH4w_wR_eq]
    exact mul_pos (Real.exp_pos _) (trkH4w_Wcal_pos m q k z)
  · refine ⟨Real.toNNReal (C0 + 2 * (k : ℝ) * (L : ℝ)), fun s => ?_⟩
    exact trkH4w_drift_lip φ N hN T C0 hT hC0 E hElip L hL s
  · exact ⟨C0 + (k : ℝ) * M, fun s z => trkH4w_drift_bdd φ N hN T C0 hT hC0 E hE M hM s z⟩
  · intro ν hν0 hν1 s hs z
    exact trkH4w_bracket_le φ hφ m hm T C0 lam0 hT hC0 hl N hN E hE q hq ν hν0 hν1 s hs z

end VPFPChaos.Tracking.H4.Close
