module

public import CoulombCutoff.Long.S4Pair.ShortAverageMediumCap

/-! Integrate the weighted medium-shell cost with a single measurable
tube envelope, without requiring the cost or its time mask to be measurable. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- Where a directed pair contributes, the actual weights obey the short-time
acceleration bounds. A representative relative velocity controls its
instantaneous speed and gives the same envelope across the whole block. -/
theorem shortAvg_medium_weighted_window {c : AvgCtx} {X V : ℝ → Pos} (u : Pos)
    {a b J Cv r N m M Λ t₀ : ℝ} (hJ : 0 ≤ J) (hCv : 0 < Cv) (hr : 0 < r)
    (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1) (hu : 0 < ‖u‖) (hM : 0 ≤ M)
    (hMU : m*M ≤ ‖u‖) (hMR : m^2*M ≤ r) (hΛ : 0 ≤ Λ)
    (hX : ∀ s, HasDerivAt X (V s) s) (hv : ∀ s ∈ Icc 0 J, ‖V s-u‖ ≤ ‖u‖/2)
    (z z' : ℝ → Phase) (H : Set ℝ) (B Gx Gv bx bv : ℝ → ℝ)
    (hpair : ∀ t ∈ Icc a b, t ∈ H →
      let v := ‖(z t).2 - (z' t).2‖
      let w := visitTimeR c (3*r) m (t₀+t) (z t) (z' t)
      v ≤ 2*‖u‖ ∧ 0 ≤ Gx t ∧ 0 ≤ Gv t ∧ bx t ≤ m*M ∧ bv t ≤ M ∧
      B t ≤ Λ*(v/(N*m*r^2))*w ∧
      Gx t ≤ Λ*((1/r^2+v/r^3)/N)*w ∧ Gv t ≤ Λ*((1/r^2+m*v/r^3)/N)*w)
    (htravel : ∀ t ∈ Icc a b, t ∈ H → ∀ s ∈ Ioc 0 m,
      ‖c.relPos (t₀+t) s (z t) (z' t)‖ ≤ 3*r → t+s ∈ Icc 0 J ∧ ‖X (t+s)‖ ≤ Cv*r) :
    ∃ major : ℝ → ℝ≥0∞, Measurable major ∧
      (∀ t ∈ Icc a b, H.indicator (fun t => ENNReal.ofReal (B t+Gx t*bx t+Gv t*bv t)) t ≤ major t) ∧
      (∫⁻ t in Icc a b, major t) ≤ ENNReal.ofReal ((4*Λ)*(32*Cv/(N*r))) := by
  classical
  let cost := H.indicator (fun t => ENNReal.ofReal (B t+Gx t*bx t+Gv t*bv t))
  have hΛ' : 0 ≤ 4*Λ := by positivity
  refine shortAvg_medium_pair_envelope (c := c) (t₀ := t₀) u hJ hCv hr hN hm hm1 hu hM hMU hMR hΛ'
    hX hv z z' cost ?_ ?_
  · intro t ht
    by_cases h : t ∈ H
    · rw [show cost t = ENNReal.ofReal (B t+Gx t*bx t+Gv t*bv t) from Set.indicator_of_mem h _]
      let v := ‖(z t).2 - (z' t).2‖
      let w := visitTimeR c (3*r) m (t₀+t) (z t) (z' t)
      have hw : 0 ≤ w := ENNReal.toReal_nonneg
      obtain ⟨hU, hx, hy, hb, he, hB, hBx, hBy⟩ := hpair t ht h
      have hh := shortAvg_medium_weighted_cap hN hm hr hM hΛ hw (norm_nonneg ((z t).2 - (z' t).2))
        hU hx hy hb he hB hBx hBy
      have hK : 0 ≤ ‖u‖/(N*m*r^2)+ M/(N*r^2)+m*M/N*(1/r^2+‖u‖/r^3) := by positivity
      rw [← ENNReal.ofReal_mul hΛ', ← ENNReal.ofReal_mul (mul_nonneg hΛ' hK)]
      exact ENNReal.ofReal_le_ofReal hh
    · rw [show cost t = 0 from Set.indicator_of_notMem h _]
      exact zero_le
  · intro t ht hc s hs huv
    have h : t ∈ H := by
      by_contra hn
      exact hc (Set.indicator_of_notMem hn _)
    exact htravel t ht h s hs huv

end CoulombCutoff
