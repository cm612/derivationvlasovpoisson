module

public import CoulombCutoff.Long.S4Pair.ShortAverageContinuedPair

/-! Transfer a shifted encounter both to the continued trajectory and to
the deterministic graph whose marks are taken at the block start. -/

@[expose] public section

namespace CoulombCutoff

open Set

set_option maxHeartbeats 1200000 in
/-- The observation time and the block start play different roles.
Only the observations need shifted marks; the graph keeps the unshifted
block-start marks. -/
theorem shortAvgExtended_shifted_visit_graph {N : ℕ} {K : Pos → Pos} {ω : ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → Config N → Config N} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hΦ : IsParticleFlow K Φ)
    (hφ : IsVlasovCharacteristic ω f φ) (hω : ω = 1 ∨ ω = -1)
    {ts a t s J C δ ρ U D R : ℝ} (hts : 0 ≤ ts) (ha : 0 ≤ a)
    (ht : a ≤ t) (hts' : t ≤ s) (hs : s ∈ Icc a (a+J))
    (hC : 1 ≤ C) (hδ : 0 ≤ δ) (Z₀ : Config N) (i j : Fin N)
    (hclose : ∀ v ∈ Icc (0 : ℝ) ts, ∀ k,
      ‖Φ v Z₀ k - φ v 0 (Z₀ k)‖ ≤ δ)
    (hLip : ∀ v ∈ Icc a s, ∀ v' ∈ ({a,t,ts} : Set ℝ), ∀ z z',
      ‖φ v v' z - φ v v' z'‖ ≤ C * ‖z-z'‖)
    {z z' : Phase}
    (hz : z.1 = (shortAvgExtended Φ φ ts Z₀ t i).1)
    (hz' : z'.1 = (shortAvgExtended Φ φ ts Z₀ t j).1)
    (hzi : ‖z - shortAvgExtended Φ φ ts Z₀ t i‖ ≤ C*δ)
    (hzj : ‖z' - shortAvgExtended Φ φ ts Z₀ t j‖ ≤ C*δ)
    (hV : ∀ v ∈ Icc a s,
      ‖(shortAvgExtended Φ φ ts Z₀ v i).2 - (shortAvgExtended Φ φ ts Z₀ v j).2‖ ≤ U)
    (hvisit : ‖(φ s t z).1 - (φ s t z').1‖ ≤ ρ)
    (hD : ρ+2*((1+2*C)*(C*δ))*(s-t)+U*(s-a)+U ≤ D)
    (hR : ρ+2*((1+2*C)*(C*δ))*(s-t)+2*((1+2*C)*(C*δ))*(s-a) ≤ R) :
    ‖(shortAvgExtended Φ φ ts Z₀ s i).1 - (shortAvgExtended Φ φ ts Z₀ s j).1‖ ≤
      ρ+2*((1+2*C)*(C*δ))*(s-t) ∧
    (shortAvgExtended Φ φ ts Z₀ a i, shortAvgExtended Φ φ ts Z₀ a j) ∈
      shortAvgTubeRel (shortAvgRefPos φ a) J D R := by
  have hc0 : 0 ≤ C := zero_le_one.trans hC
  have hv (v : ℝ) (hv : v ∈ Icc a s) (k : Fin N) :
      ‖shortAvgExtended Φ φ ts Z₀ v k - φ v 0 (Z₀ k)‖ ≤ C*δ :=
    shortAvgExtended_close_stopped hf hφ hω hts Z₀ k (ha.trans hv.1) hC hδ
      (fun w hw => hclose w hw k) (hLip v hv ts (by simp))
  have hLip' : ∀ v ∈ Icc t s, ∀ v' ∈ ({t,ts} : Set ℝ), ∀ u u',
      ‖φ v v' u - φ v v' u'‖ ≤ C * ‖u-u'‖ := by
    intro v hm v' hm' u u'
    apply hLip v ⟨ht.trans hm.1, hm.2⟩ v' _ u u'
    exact Set.mem_insert_of_mem a hm'
  have hactual := shortAvgExtended_pair_anchored_visit
    (Φ := Φ) (φ := φ) (ts := ts) (a := t) (s := s) (C := C) (δ := δ) (ρ := ρ)
    hf hΦ hφ hω hts (ha.trans ht) hts' hC hδ Z₀ i j hclose hLip'
    hz hz' hzi hzj hvisit
  refine ⟨hactual, ?_⟩
  exact shortAvg_block_ref_visit_of_actual
    (X := fun v => shortAvgExtended Φ φ ts Z₀ v i)
    (Y := fun v => shortAvgExtended Φ φ ts Z₀ v j)
    (zref := Z₀ i) (zref' := Z₀ j)
    (a := a) (s := s) (J := J) (D := D) (R := R) (U := U)
    hf hφ hω hc0 (mul_nonneg hc0 hδ) hs
    (fun v _ => (shortAvgExtended_position_hasDerivAt hΦ hφ ts Z₀ i v).hasDerivWithinAt)
    (fun v _ => (shortAvgExtended_position_hasDerivAt hΦ hφ ts Z₀ j v).hasDerivWithinAt)
    (fun v hv => hLip v hv a (by simp))
    (fun v hm => hv v hm i) (fun v hm => hv v hm j) hV hactual hD hR

end CoulombCutoff
