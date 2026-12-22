module
public import CoulombCutoff.Long.S4Pair.ShortAverageGoodInputs
public import CoulombCutoff.Long.S4Pair.ShortAverageShiftGeometry
public import CoulombCutoff.Long.S4Pair.ShortAverageFar

/-! The shifted and original configurations are used in different row
estimates: slow rows use occupation of shifted marks, far and fast rows
use clipped visit times on original marks. -/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory

set_option maxHeartbeats 600000 in
theorem shortAvg_shiftMap_visit_le {N : ℕ} (e : PairEnv)
    {Cb cc c₁ T t r m L : ℝ} {tl : ℝ → Config N → Config N}
    (htl : e.IsShiftMap Cb cc c₁ T N tl) (ht : t ∈ Icc (0 : ℝ) T)
    (hchar : IsVlasovCharacteristic e.ctx.ω e.ctx.f e.ctx.φ)
    (hL : 0 ≤ L) (hm : 0 ≤ m) (hLm : L*m^2 ≤ 1/4)
    (hLip : ∀ s ∈ Icc (-m) m, ∀ x y : Pos,
      ‖selfField e.ctx.ω e.ctx.f (t+s) x - selfField e.ctx.ω e.ctx.f (t+s) y‖ ≤ L*‖x-y‖)
    (hr : 4*m*etaScale e.β N ≤ r) (Z : Config N)
    (hnear : ∀ i, ‖tl t Z i - Z i‖ ≤ etaScale e.β N) (i j : Fin N) :
    visitTimeR e.ctx (3*r) m t (tl t Z i) (tl t Z j) ≤
      visitTimeR e.ctx (4*r) m t (Z i) (Z j) := by
  have hs := (htl t ht Z).2
  have hn (k : Fin N) : ‖(tl t Z k).2-(Z k).2‖ ≤ etaScale e.β N :=
    (norm_snd_le (tl t Z k-Z k)).trans (hnear k)
  have hc := shortAvg_visitTime_compare e.ctx (ρ := 3*r) (l := m) (t := t)
    (d := 4*m*etaScale e.β N) (tl t Z i) (tl t Z j) (Z i) (Z j) (by
      intro s h
      exact shortAvg_relPos_of_vel_shift hchar hL hm hLm hLip
        (hs i).1 (hs j).1 (hn i) (hn j) ⟨by linarith [h.1], h.2⟩)
  refine hc.trans ?_
  unfold visitTimeR
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  · apply measure_mono
    rintro s ⟨hs₁,hs₂⟩
    exact ⟨hs₁.trans (by linarith : 3*r+4*m*etaScale e.β N ≤ 4*r),hs₂⟩

set_option maxHeartbeats 600000 in
theorem shortAvg_shiftMap_verySlow_count {N : ℕ} (e : PairEnv)
    {Cb cc c₁ T t r L C₁ C₂ : ℝ} {tl : ℝ → Config N → Config N}
    (htl : e.IsShiftMap Cb cc c₁ T N tl) (ht : t ∈ Icc (0 : ℝ) T)
    (hchar : IsVlasovCharacteristic e.ctx.ω e.ctx.f e.ctx.φ)
    (hN : 1 ≤ N) (hβ : e.β ∈ Icc (1/2 : ℝ) (14/25)) (hκ : 0 ≤ e.κ)
    (hC₁ : 48*(L+1) < C₁) (hC₂ : 0 ≤ C₂) (hL : 0 ≤ L)
    (hk : (L+1)*3*mLong e.β e.κ N ≤ 1/32)
    (hLip : ∀ s ∈ Icc (0 : ℝ) (mLong e.β e.κ N), ∀ x y : Pos,
      ‖selfField e.ctx.ω e.ctx.f (t+s) x - selfField e.ctx.ω e.ctx.f (t+s) y‖ ≤ L*‖x-y‖)
    (hr : 0 < r) (hr20 : r ≤ lScale N ^ (-20 : ℝ))
    (Z : Config N) (hocc : OccupationCondition e.β C₁ C₂ Z)
    (hnear : ∀ i, ‖tl t Z i - Z i‖ ≤ etaScale e.β N) (i : Fin N) :
    (((Finset.univ.erase i).filter (fun j =>
      ‖(tl t Z i).2-(tl t Z j).2‖ ≤ lScale N ^ (-5 : ℝ) ∧
      0 < visitTimeR e.ctx (3*r) (mLong e.β e.κ N) t (tl t Z i) (tl t Z j))).card : ℝ)
      ≤ (729*C₂)*(Real.log N+8) := by
  classical
  have hshift := shortAvg_shifted_occupation e hβ.2 hN htl ht Z hocc hnear
  refine le_trans ?_ (shortAvg_verySlow_count hchar hN hβ hκ hC₁ (by positivity)
    hL hk hLip hr hr20 (tl t Z) hshift i)
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (fun j hj => by
    obtain ⟨hj', hvel, hv⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj', hvel, shortAvg_positive_visitTime hv⟩)

end CoulombCutoff
