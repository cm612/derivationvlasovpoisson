module

public import VPFPChaos.Tracking.H4.Close.DZero
public import VPFPChaos.Tracking.H4.Close.DWeak
public import VPFPChaos.Tracking.H4.Close.DRef
public import VPFPChaos.Tracking.H4.Close.DFrozen
public import VPFPChaos.Tracking.H4.Close.DUnif

/-!
# The weak claim of the H4 closing

The measurability and identity facts at a positive time come from the family construction, and at
time zero from the file `DZero`. Both feed the density core, and the weak inequality is then
obtained from `trkH4d_weakIneq`.

Main declaration: `trkH4d_weakClaim`, which proves `trkH4c_WeakClaim`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2
open VPFPChaos.Tracking.H1Time VPFPChaos.Tracking.H3Close

/-- The five measurability and identity facts of the density data at a positive time. -/
lemma trkH4d_facts_pos {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {fIn : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fIn)]
    (hφ : trkH2_Mollifier φ) (hN1 : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT0 : 0 ≤ T) (hk : k ≤ n)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (mfun : ℝ → ℝ)
    (hB : trkH2_Backward ν t E u Gfun) :
    Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun p) ∧
    Measurable (trkH4d_Xs hk N hN0 hn ν hν t) ∧
    Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_srcCl φ N ν E k hk α Gfun t hN0 hn hν p) ∧
    (∀ i : Fin k, Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_Vp φ N E hk i t hN0 hn ν hν p)) ∧
    (∀ s ∈ Icc (0 : ℝ) t, trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
      = trkH4d_pf (sampleLaw n fIn W) (trkH4d_Xs hk N hN0 hn ν hν t)
          (fun p => trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α t u mfun p) s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact trkH4d_Wcl_meas hφ hN1 hE hN0 hn hν hB ht0 htT (mfun := mfun)
      (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW
  · have hRm := trkH4d_Rcl_meas hN0 hn hν (t := t) (Measure.pi fun _ : Fin n => initialMeasure fIn)
      W hW
    unfold trkH4d_Xs trkH2_sub
    exact measurable_pi_iff.2 fun i => (measurable_pi_apply (Fin.castLE hk i)).comp hRm
  · exact trkH4d_srcCl_meas (m := m) (b := b) (M0 := M0) (α := α) hk hφ hN1 hE hN0 hn hν hB ht0
      htT (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW
  · intro i
    exact trkH4d_Vp_meas hk hφ hN1 hE ht0.le htT i hN0 hn hν
      (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW
  · intro s hs
    exact trkH4d_pf_ref hφ hN1 hE hN0 hn hν hT0 hk W hW Z hZ htT ht0 hB hs

/-- The weak claim of the H4 closing, for every time in `[0, T]`. -/
theorem trkH4d_weakClaim : trkH4c_WeakClaim := by
  intro T C0 m κ hT hm hκ φ hφ b M0 hb hM0 L0 hL0 N ν hN hIn fIn W E γ C₀' hC₀ hRef
    n hn1 hn2 Z hZ t ht u Gfun mfun hB k hk α hα
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hν : 0 < ν :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hNr _) (Real.exp_pos _)) hIn.1
  have hn : 0 < n := VPFPChaos.Tracking.F3.trkF3_n_pos_of_lower hN hn1
  have hT0 : (0 : ℝ) ≤ T := hT.le
  have hW := hRef.wiener
  have hE := hRef.E_smooth
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.F1.trkF1_initialMeasure_isProb hRef.mass
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    obtain ⟨hG, hX, hS, hV, hP⟩ := trkH4d_facts_zero (α := α) (mfun := mfun) hφ hN1 hE hN0 hn hν
      hT0 hk W hW Z hZ hB
    obtain ⟨g, S, J, 𝒦, M, hK, hgm, hSm, hJm, hbd, hzr, hkId, hSId, hJId, hFInt⟩ :=
      trkH4d_densities_core hT hm hκ hφ hb hM0 hL0 hN hIn hRef hn1 hn2 hZ (le_refl (0 : ℝ)) hT0
        mfun hB hk hα hN0 hn hν hG hX hS hV hP
    refine ⟨g, S, J, 𝒦, M, hK, hgm, hSm, hJm, hbd, hzr, hkId, hSId, hJId, ?_⟩
    exact trkH4d_weakIneq hT hm hκ hφ hb hM0 hL0 hN hIn hC₀ hRef hn1 hn2 hZ ht mfun hB hk hα
      g S J 𝒦 hgm (fun s z => (hbd s z).1) (fun s z hz => (hzr s z hz).1) hkId hSId hJId hFInt
  · obtain ⟨hG, hX, hS, hV, hP⟩ := trkH4d_facts_pos (α := α) (mfun := mfun) hφ hN1 hE hN0 hn hν
      hT0 hk W hW Z hZ hpos ht.2 hB
    obtain ⟨g, S, J, 𝒦, M, hK, hgm, hSm, hJm, hbd, hzr, hkId, hSId, hJId, hFInt⟩ :=
      trkH4d_densities_core hT hm hκ hφ hb hM0 hL0 hN hIn hRef hn1 hn2 hZ hpos.le ht.2
        mfun hB hk hα hN0 hn hν hG hX hS hV hP
    refine ⟨g, S, J, 𝒦, M, hK, hgm, hSm, hJm, hbd, hzr, hkId, hSId, hJId, ?_⟩
    exact trkH4d_weakIneq hT hm hκ hφ hb hM0 hL0 hN hIn hC₀ hRef hn1 hn2 hZ ht mfun hB hk hα
      g S J 𝒦 hgm (fun s z => (hbd s z).1) (fun s z hz => (hzr s z hz).1) hkId hSId hJId hFInt

end VPFPChaos.Tracking.H4.Close
