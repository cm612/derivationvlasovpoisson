module

public import VPFPChaos.Tracking.H4.Close.DFrozen

/-!
# Pointwise bridge from the stopped system to the regular objects

On a sample `ω` for which the stopped-system identities hold (for all `s ∈ [0,T]`), the weight of the
solution equals the killed weight `trkH4d_Wcl`; where the killed weight is nonzero, the solution equals
the regular configuration. Consequently the source, the sub-configuration and the flux vector of the
solution agree with the regular ones wherever the weight is nonzero, and both sides vanish elsewhere.

Main declarations: `trkH4d_weight_eq`, `trkH4d_alive_of_Wcl_ne`, `trkH4d_source_eq`, `trkH4d_Vfro_eq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2

/-- The killed weight vanishes unless the stop has not happened. -/
lemma trkH4d_alive_of_wR_ne {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n : ℕ}
    (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) {k : ℕ} {Gfun : ℝ → Phase → Pos} {α q : ℝ}
    {t : ℝ} {u : ℝ → Phase → ℝ} {mfun : ℝ → ℝ} (ω : Config n × Noise n)
    (h : trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω ≠ 0) :
    ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω := by
  by_contra hc
  apply h
  simp [trkH2a_wR, hc]

/-- On a sample satisfying the stopped-system identities, the weight of the solution is the killed weight,
and a nonzero killed weight forces the solution to be the regular configuration. -/
lemma trkH4d_weight_eq {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n : ℕ}
    (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) {k : ℕ} (hk : k ≤ n) {α t q : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {Z : Config n × Noise n → ℝ → Config n} (hq0 : 0 ≤ q) (hqt : q ≤ t) (htT : t ≤ T)
    (ω : Config n × Noise n)
    (hω : ∀ s ∈ Icc (0 : ℝ) T,
      (trkH2_chi φ m N b M0 T E (Z ω) s = 1 ↔
          ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) ∧
        (ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω →
          Z ω s = trkH2a_R N n hN0 hn ν hν ω s.toNNReal)) :
    trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t q ω
        = trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω ∧
      (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω ≠ 0 →
        Z ω q = trkH2a_R N n hN0 hn ν hν ω q.toNNReal) := by
  refine ⟨trkH2a_weight_eq_wR hN0 hn hν hk hq0 hqt htT ω hω, fun h => ?_⟩
  have hlive := trkH4d_alive_of_wR_ne (φ := φ) (m := m) (b := b) (M0 := M0) (T := T) (E := E)
    hN0 hn hν (k := k) (Gfun := Gfun) (α := α) (t := t) (u := u) (mfun := mfun) ω h
  exact (hω q ⟨hq0, hqt.trans htT⟩).2 hlive

/-- The source of the solution equals the frozen source at the regular configuration. -/
lemma trkH4d_source_eq {φ : Pos → ℝ} {N : ℕ} {ν : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ}
    (hk : k ≤ n) {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {m b M0 T : ℝ}
    (Z : Config n × Noise n → ℝ → Config n) (s : ℝ) (ω : Config n × Noise n) :
    trkH2_source φ N ν E k hk α u Gfun Z s ω
      = trkH2_sourceAt φ N ν E k hk α Gfun s (Z ω s) := by
  unfold trkH2_source trkH2_sourceAt trkH2_c trkH2_D
  rfl

/-- The flux vector of the solution equals the frozen flux vector at the regular configuration. -/
lemma trkH4d_Vfro_eq {φ : Pos → ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n k : ℕ} (hk : k ≤ n)
    (Z : Config n × Noise n → ℝ → Config n) (s : ℝ) (ω : Config n × Noise n) (i : Fin k) :
    trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, (if k ≤ (j : ℕ) then
            trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
      = trkH2_Vfro φ N E hk i s (Z ω s) := by
  unfold trkH2_Vfro trkH2_c trkH2_D
  rfl

end VPFPChaos.Tracking.H4.Close
