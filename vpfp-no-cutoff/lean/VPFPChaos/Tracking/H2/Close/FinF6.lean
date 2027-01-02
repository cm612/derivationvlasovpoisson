module

public import VPFPChaos.Tracking.H2.Close.FinF5

/-!
# H2 closing, FinF6: the interval inequality `trkH2f_main`

This is the integrated `trkH2All` inequality for `0 ≤ s ≤ r ≤ t ≤ T` and a fixed test function.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- The Dynkin integrand on `(0,t)` is the sum of the three family functionals. -/
lemma trkH2f_FG {φ : Pos → ℝ} {m bz M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n : ℕ}
    (hφ : trkH2_Mollifier φ) (hN1 : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) {t : ℝ} (htT : t ≤ T) (ht : 0 < t)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH2_Backward ν t E u Gfun) {α : ℝ} {k : ℕ} (hk : k ≤ n)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    {C₀ : ℝ} (hEb : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖E s x‖ ≤ C₀)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) t) (p : Config n × Noise n) :
    trkH2f_F φ m N bz M0 T E hN0 hn ν hν Gfun α t hk ψ u mfun q p
      = trkH2f_Gen φ m N bz M0 T E n hN0 hn ν hν Gfun α t k u mfun (trkH2f_H1 φ N ν E hk ψ) q p
        + trkH2f_Gen φ m N bz M0 T E n hN0 hn ν hν Gfun α t k u mfun (trkH2f_H2 φ N E hk ψ) q p
        + trkH2f_Gen φ m N bz M0 T E n hN0 hn ν hν Gfun α t k u mfun
            (trkH2f_H3 φ N ν E hk α Gfun ψ) q p := by
  rw [trkH2f_F_eq (m := m) (b := bz) (M0 := M0) (T := T) (C₀ := C₀) (M := 0) (α := α) hφ hN1 hN0 hn hν hk
    hB ht hψ hE hψc htT mfun α hEb hq p]
  exact trkH2f_Gen_add (N := N) (n := n) (k := k) (m := m) (b := bz) (M0 := M0) (T := T) (α := α) (t := t)
    mfun hN0 hn hν (trkH2f_H1 φ N ν E hk ψ) (trkH2f_H2 φ N E hk ψ) (trkH2f_H3 φ N ν E hk α Gfun ψ) q p

theorem trkH2f_main {φ : Pos → ℝ} {m bz M0 T : ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ) (hN : 2 ≤ N)
    {E : ℝ → Pos → Pos} (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (htT : t ≤ T) (ht : 0 < t) {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    {mfun : ℝ → ℝ} (hB : trkH2_Backward ν t E u Gfun) {α : ℝ} {k : ℕ} (hk : k ≤ n)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) {K : ℝ} (hK : IsC3b ψ K) {C₀ : ℝ}
    (hEb : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖E s x‖ ≤ C₀)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    ∫ z, ψ z ∂(trkH2_hk φ m N bz M0 T E k hk α u Gfun mfun fIn W Z t r)
      ≤ ∫ z, ψ z ∂(trkH2_hk φ m N bz M0 T E k hk α u Gfun mfun fIn W Z t s)
        + ∫ q in s..r, ((∫ z, genK ν ψ z (trkH2_drift φ (trkH2_a N) N E k q z)
              ∂(trkH2_hk φ m N bz M0 T E k hk α u Gfun mfun fIn W Z t q))
          + trkH2_fluxPair φ m N bz M0 T E k hk α u Gfun mfun fIn W Z t q ψ
          + trkH2_absSourcePair φ m N ν bz M0 T E k hk α u Gfun mfun fIn W Z t q ψ) := by
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI : IsFiniteMeasure (sampleLaw n fIn W) := by unfold sampleLaw; infer_instance
  have hN1 : 1 ≤ N := by omega
  have hr0 : r ∈ Icc (0 : ℝ) t := ⟨hs.trans hsr, hrt⟩
  have hs0 : s ∈ Icc (0 : ℝ) t := ⟨hs, hsr.trans hrt⟩
  have hmem : ∀ q ∈ Icc s r, q ∈ Icc (0 : ℝ) t := fun q hq => ⟨hs.trans hq.1, hq.2.trans hrt⟩
  obtain ⟨C, hC⟩ := trkH2f_families_bound (m := m) (b := bz) (M0 := M0) (T := T) (α := α) hk hφ
    hN hN0 hn hν ht htT hB hψ hψc hK hEb
  obtain ⟨hm1, C1, hb1⟩ := trkH2f_Gen_good (m := m) (b := bz) (M0 := M0) (T := T) (α := α)
    (k := k) hφ hN1 hE hN0 hn hν hB ht htT mfun (Measure.pi fun _ : Fin n => initialMeasure fIn)
    W hW (trkH2f_H1 φ N ν E hk ψ) (trkH2f_H1_meas (t := t) hk hφ hN1 hE hψ)
    ⟨C, fun q hq p hl => (hC q hq p hl).1⟩
  obtain ⟨hm2, C2, hb2⟩ := trkH2f_Gen_good (m := m) (b := bz) (M0 := M0) (T := T) (α := α)
    (k := k) hφ hN1 hE hN0 hn hν hB ht htT mfun (Measure.pi fun _ : Fin n => initialMeasure fIn)
    W hW (trkH2f_H2 φ N E hk ψ) (trkH2f_H2_meas (t := t) hk hφ hN1 hE ht.le htT hψ)
    ⟨C, fun q hq p hl => (hC q hq p hl).2.1⟩
  obtain ⟨hm3, C3, hb3⟩ := trkH2f_Gen_good (m := m) (b := bz) (M0 := M0) (T := T) (α := α)
    (k := k) hφ hN1 hE hN0 hn hν hB ht htT mfun (Measure.pi fun _ : Fin n => initialMeasure fIn)
    W hW (trkH2f_H3 φ N ν E hk α Gfun ψ) (trkH2f_H3_meas (t := t) hk hφ hN1 hE ht htT hB hψ)
    ⟨C, fun q hq p hl => (hC q hq p hl).2.2⟩
  obtain ⟨hm3a, C3a, hb3a⟩ := trkH2f_Gen_good (m := m) (b := bz) (M0 := M0) (T := T) (α := α)
    (k := k) hφ hN1 hE hN0 hn hν hB ht htT mfun (Measure.pi fun _ : Fin n => initialMeasure fIn)
    W hW (trkH2f_H3a φ N ν E hk α Gfun ψ)
    (continuous_abs.measurable.comp (trkH2f_H3_meas (t := t) hk hφ hN1 hE ht htT hB hψ))
    ⟨C, fun q hq p hl => by
      show |(|trkH2f_H3 φ N ν E hk α Gfun ψ q (trkH2a_R N n hN0 hn ν hν p q.toNNReal)|)| ≤ C
      rw [abs_abs]
      exact (hC q hq p hl).2.2⟩
  have hchain := trkH2f_chain (sampleLaw n fIn W) hs hsr hrt
    (fun q p => trkH2f_F φ m N bz M0 T E hN0 hn ν hν Gfun α t hk ψ u mfun q p)
    (trkH2f_Gen φ m N bz M0 T E n hN0 hn ν hν Gfun α t k u mfun (trkH2f_H1 φ N ν E hk ψ))
    (trkH2f_Gen φ m N bz M0 T E n hN0 hn ν hν Gfun α t k u mfun (trkH2f_H2 φ N E hk ψ))
    (trkH2f_Gen φ m N bz M0 T E n hN0 hn ν hν Gfun α t k u mfun (trkH2f_H3 φ N ν E hk α Gfun ψ))
    (trkH2f_Gen φ m N bz M0 T E n hN0 hn ν hν Gfun α t k u mfun (trkH2f_H3a φ N ν E hk α Gfun ψ))
    (C1 := C1) (C2 := C2) (C3 := C3) (C3a := C3a)
    (fun q hq p => trkH2f_FG hφ hN1 hE hN0 hn hν htT ht hB hk hψ hψc hEb hq p)
    hm1 hb1 hm2 hb2 hm3 hb3 hm3a hb3a
    (fun q hq p => trkH2f_Gen_le mfun hN0 hn hν hk hq p)
    (fun q => ∫ z, genK ν ψ z (trkH2_drift φ (trkH2_a N) N E k q z)
      ∂(trkH2_hk φ m N bz M0 T E k hk α u Gfun mfun fIn W Z t q))
    (fun q => trkH2_fluxPair φ m N bz M0 T E k hk α u Gfun mfun fIn W Z t q ψ)
    (fun q => trkH2_absSourcePair φ m N ν bz M0 T E k hk α u Gfun mfun fIn W Z t q ψ)
    (fun q hq => trkH2f_H1_eq hφ hN1 hE hN0 hn hν hT fIn W hW Z hsol hk htT ht hB hψ
      (hmem q hq).1 (hmem q hq).2)
    (fun q hq => trkH2f_fluxPair_eq (t := t) hφ hN1 hE hN0 hn hν hT fIn W hW Z hsol htT hk
      (hmem q hq).1 (hmem q hq).2)
    (fun q hq => trkH2f_absSource_eq (t := t) hφ hN1 hE hN0 hn hν hT fIn W hW Z hsol htT hk
      (hmem q hq).1 (hmem q hq).2)
  have hDyn := trkH2f_dynkin (m := m) (bz := bz) (M0 := M0) (T := T) (mfun := mfun) (α := α)
    (k := k) hφ hN1 hE hN0 hn hν hT fIn W hW Z hsol htT ht hB hk hψ hψc hψ0 hEb hs hsr hrt
  rw [trkH2f_psi_hk hφ hN1 hE hN0 hn hν hT fIn W hW Z hsol htT ht hB hk hψ hr0,
    trkH2f_psi_hk hφ hN1 hE hN0 hn hν hT fIn W hW Z hsol htT ht hB hk hψ hs0]
  exact hDyn.trans (add_le_add_right hchain _)

end VPFPChaos.Tracking.H2.Close
