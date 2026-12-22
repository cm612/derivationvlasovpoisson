module

public import CoulombCutoff.Long.S5Paths.Exponents
public import CoulombCutoff.Long.S5Paths.PartnerGridAux
public import CoulombCutoff.Long.S5Paths.SlowPartners

@[expose] public section

namespace CoulombCutoff

/-- Uniform margins in the speed cutoff: the near-force radius is below `η`, and the lowest
counted speed is above `L⁻⁶` and hence much larger than `η`. -/
theorem partner_speed_scale_bounds {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    {N : ℕ} (hN : 2 ≤ N) {T Δ U H a LJ : ℝ}
    (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    (rangeOf β).bsc N ≤ etaScale β N ∧ etaScale β N ≤ lScale N ^ (-(9 : ℝ)) ∧
      lScale N ^ (-(6 : ℝ)) ≤ (rangeOf β).Vcut N H U ∧
      (N : ℝ)⁻¹ ≤ (rangeOf β).Vcut N H U := by
  have hL := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  obtain ⟨hH, _, hh0, hh1, hz0, _, _, _⟩ := scale_exponents hr hN hs
  have hQ : 9 ≤ QExp β := by unfold QExp; linarith [hβ.2]
  have hQ' : QExp β ≤ 10.5 := by unfold QExp; linarith [hβ.1]
  have hη := etaScale_eq β (show 1 ≤ N by omega)
  have heb : (rangeOf β).eb = -12.5 := by rcases hr with h | h <;> rw [h] <;> rfl
  have hV : lScale N ^ (-(6 : ℝ)) ≤ (rangeOf β).Vcut N H U := by
    have hHinv : H⁻¹ = lScale N ^ hExpo N H := by
      unfold hExpo
      rw [Real.rpow_neg hL0.le, Real.rpow_logb hL0 hL.ne' hH]
    unfold PathRange.Vcut
    rw [hHinv, ← Real.rpow_add hL0]
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    unfold PathRange.theta
    rcases hr with h | h <;> rw [h] at hh1 hz0 ⊢ <;>
      norm_num [stdRange, extRange] at hh1 hz0 ⊢ <;> linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨?_, ?_, hV, ?_⟩
  · rw [PathRange.bsc, heb, hη]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  · rw [hη]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  · have he : lScale N ^ (-(42 : ℝ)) = (N : ℝ)⁻¹ := by
      unfold lScale
      rw [← Real.rpow_mul hN0.le, show (1 / 42 : ℝ) * -42 = -1 by norm_num, Real.rpow_neg_one]
    rw [← he]
    exact (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)).trans hV

/-- Any fixed multiple of the stopped error scale is below the lowest counted speed
once the particle count is large enough, uniformly over all path windows. -/
theorem partner_speed_eventually {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (D : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ T Δ U H a LJ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ → D * etaScale β N ≤ (rangeOf β).Vcut N H U := by
  obtain ⟨N₀, hN₀⟩ := lScale_rpow_eventually (e := 3) (by norm_num) (max D 0)
  refine ⟨max N₀ 2, fun N hN T Δ U H a LJ hs => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hL := one_lt_lScale hN2
  have hη : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
  obtain ⟨_, hη', hV, _⟩ := partner_speed_scale_bounds hβ hN2 hs
  calc D * etaScale β N ≤ max D 0 * etaScale β N :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hη
       _ ≤ lScale N ^ (3 : ℝ) * lScale N ^ (-(9 : ℝ)) :=
        mul_le_mul (hN₀ N ((le_max_left _ _).trans hN)) hη' hη (by positivity)
       _ = lScale N ^ (-(6 : ℝ)) := by
         rw [← Real.rpow_add (by linarith), show (3 : ℝ) + -9 = -6 by norm_num]
       _ ≤ _ := hV

/-- The fast-contact contribution has a uniform spare power of the logarithmic scale. -/
theorem partner_fast_cost {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    {N : ℕ} (hN : 2 ≤ N) {T Δ U H a LJ : ℝ}
    (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    etaScale β N ^ 2 / (N : ℝ) ≤
      lScale N ^ (-(1 : ℝ)) * (rangeOf β).xi β N H U := by
  let L := lScale N
  let r := rangeOf β
  have hL : 1 < L := one_lt_lScale hN
  have hL0 : 0 < L := by linarith
  have hr : r = stdRange ∨ r = extRange := by
    unfold r rangeOf
    split_ifs <;> simp
  obtain ⟨_, _, hh0, hh1, hz0, _, _, _⟩ := scale_exponents hr hN hs
  have hQ : 9 ≤ QExp β := by unfold QExp; linarith [hβ.2]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have heN : L ^ (42 : ℝ) = N := by
    unfold L lScale
    rw [← Real.rpow_mul hN0.le, show (1 / 42 : ℝ) * 42 = 1 by norm_num, Real.rpow_one]
  change etaScale β N ^ 2 / (N : ℝ) ≤ L ^ (-(1 : ℝ)) * r.xi β N H U
  rw [← heN, PathRange.xi, etaScale_eq β (by omega)]
  change (L ^ (-QExp β)) ^ 2 / L ^ (42 : ℝ) ≤
    L ^ (-(1 : ℝ)) * (L ^ (-QExp β) * L ^ (-(r.theta N H U)))
  rw [pow_two, ← Real.rpow_add hL0, ← Real.rpow_sub hL0,
    ← Real.rpow_add hL0, ← Real.rpow_add hL0]
  refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
  unfold PathRange.theta
  rcases hr with h | h <;> rw [h] at hh1 hz0 ⊢ <;>
    norm_num [stdRange, extRange] at hh1 hz0 ⊢ <;> linarith

/-- Cost of the labels omitted from the third-particle tests in the extended range. -/
theorem partner_omitted_cost {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hβext : 67 / 120 < β) {N : ℕ} (hN : 2 ≤ N) {T Δ U H a LJ : ℝ}
    (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    lScale N ^ (3.9 : ℝ) * etaScale β N ^ 2 / U ≤
      lScale N ^ (-(0.19 : ℝ)) * (rangeOf β).xi β N H U := by
  let L := lScale N
  have hL : 1 < L := one_lt_lScale hN
  have hL0 : 0 < L := by linarith
  have hr : rangeOf β = extRange := by simp [rangeOf, hβext.not_ge]
  obtain ⟨_, hU, h0, h1, hz0, hz1, _, hrel⟩ :=
    scale_exponents (Or.inr hr) hN hs
  rw [hr] at h1 hz0 hz1 hrel
  let u := Real.logb L U
  have hmin : Real.logb L (min U 1) = min u 0 := by
    rcases le_total U 1 with h | h
    · have hle : u ≤ 0 := Real.logb_nonpos hL hU.le h
      rw [min_eq_left h, min_eq_left hle]
    · have hle : 0 ≤ u := Real.logb_nonneg hL h
      rw [min_eq_right h, Real.logb_one, min_eq_right hle]
  have hQ : 9.24 ≤ QExp β ∧ QExp β ≤ 9.275 := by unfold QExp; constructor <;> linarith [hβ.2]
  have hExp : ExtExp (QExp β) (hExpo N H) (extRange.zStar N H U) := by
    refine ⟨hQ.1, hQ.2, h0, ?_, hz0, ?_⟩ <;> norm_num [extRange] at h1 hz1 ⊢ <;> assumption
  have hrel' : hExpo N H - min u 0 = extRange.zStar N H U + extRange.zOff := by
    change hExpo N H - Real.logb L (min U 1) = _ at hrel
    rwa [hmin] at hrel
  have hc := near_cost_ext hExp hrel' 
  have hUeq : L ^ u = U := Real.rpow_logb hL0 hL.ne' hU
  rw [hr, PathRange.xi, etaScale_eq β (by omega : 0 < N)]
  nth_rw 1 [← hUeq]
  change L ^ (3.9 : ℝ) * (L ^ (-QExp β)) ^ 2 / L ^ u ≤
    L ^ (-(0.19 : ℝ)) * (L ^ (-QExp β) * L ^ (-(extRange.theta N H U)))
  rw [pow_two, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_sub hL0,
    ← Real.rpow_add hL0, ← Real.rpow_add hL0, PathRange.theta_eq]
  exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)

/-- The four contributions to one partner's impulse fit inside the target `L^(-δ/8)`
after accounting for the two logarithmic grid indices. -/
theorem partner_impulse_budget_eventually (Cslow Cgrid Cfast Cnear : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Cslow * lScale N ^ (-(deltaPath / 4)) +
        Cgrid * (partnerGrid N + 1 : ℝ) ^ 2 * lScale N ^ (-(0.005 : ℝ)) +
        Cfast * lScale N ^ (-(1 : ℝ)) +
        Cnear * lScale N ^ (-(0.19 : ℝ)) ≤ lScale N ^ (-(deltaPath / 8)) := by
  let r := deltaPath / 8
  let q := ((0.005 : ℝ) - r) / 42
  obtain ⟨N₁, h₁⟩ := lScale_rpow_eventually (e := deltaPath / 4 - r)
    (by norm_num [r, deltaPath]) (4 * Cslow)
  obtain ⟨N₂, h₂⟩ := partnerGrid_eventually_le (e := q)
    (by norm_num [q, r, deltaPath]) (4 * Cgrid)
  obtain ⟨N₃, h₃⟩ := lScale_rpow_eventually (e := 1 - r)
    (by norm_num [r, deltaPath]) (4 * Cfast)
  obtain ⟨N₄, h₄⟩ := lScale_rpow_eventually (e := (0.19 : ℝ) - r)
    (by norm_num [r, deltaPath]) (4 * Cnear)
  refine ⟨max 2 (max (max N₁ N₂) (max N₃ N₄)), fun N hN => ?_⟩
  have hw : 2 ≤ N := by omega
  have hL : 0 < lScale N := by linarith [one_lt_lScale hw]
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hab (C j : ℝ) (hc : 4 * C ≤ lScale N ^ (j - r)) :
      C * lScale N ^ (-j) ≤ lScale N ^ (-r) / 4 := by
    calc C * lScale N ^ (-j) ≤ (lScale N ^ (j - r) / 4) * lScale N ^ (-j) :=
          mul_le_mul_of_nonneg_right (by linarith only [hc]) (Real.rpow_nonneg hL.le _)
         _ = (lScale N ^ (j - r) * lScale N ^ (-j)) / 4 := by ring
         _ = _ := by rw [← Real.rpow_add hL, show j - r + -j = -r by ring]
  have hNq : (N : ℝ) ^ q = lScale N ^ ((0.005 : ℝ) - r) := by
    unfold q lScale
    rw [← Real.rpow_mul hNr.le]
    congr 1 <;> ring
  have hgrid : 4 * (Cgrid * (partnerGrid N + 1 : ℝ) ^ 2) ≤ lScale N ^ ((0.005 : ℝ) - r) := by
    rw [← hNq, ← mul_assoc]
    exact h₂ N (by omega)
  linarith only [hab Cslow (deltaPath / 4) (h₁ N (by omega)),
    hab (Cgrid * (partnerGrid N + 1 : ℝ) ^ 2) 0.005 hgrid,
    hab Cfast 1 (h₃ N (by omega)), hab Cnear 0.19 (h₄ N (by omega))]

end CoulombCutoff
