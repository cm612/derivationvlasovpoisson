module
public import RepulsiveChaos.Restart.Rest.Canonical.Split
public import RepulsiveChaos.Restart.Rest.Canonical.TinyBallB
public import RepulsiveChaos.Restart.Shell.Taylor.Visit
public import RepulsiveChaos.Restart.Rest.Canonical.Arithmetic

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

theorem shellU_le_core (δ : ℝ) (N : ℕ) (hN : 1≤N) (r : ℝ) (hr : 0<r) :
    shellU δ N r≤charge N/coreRadius δ N := by
  have hc : 0<coreRadius δ N := by unfold coreRadius;positivity
  have hm : 0<max r (coreRadius δ N) := hr.trans_le (le_max_left _ _)
  unfold shellU
  rw [div_le_div_iff₀ (sq_pos_of_pos hm) hc]
  have hmul := mul_le_mul (le_max_left r (coreRadius δ N)) (le_max_right r (coreRadius δ N)) hc.le hm.le
  nlinarith only [mul_le_mul_of_nonneg_left hmul (show 0≤charge N by unfold charge;positivity)]

theorem shellU_mass_le (δ : ℝ) (N : ℕ) (hN : 1≤N) (hδ : 0<δ) (late : Bool) (r : ℝ)
    (hr : 0<r) (hrR : r≤radiusR δ N) :
    shellU δ N r*shellMass δ N late r≤avgTau δ N*radiusR δ N := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hRT : radiusR δ N≤avgTau δ N := by unfold radiusR avgTau;exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hlag : lagEnd δ N late≤avgTau δ N := by cases late <;> simp [lagEnd,hRT]
  have hl0 : 0≤lagEnd δ N late := by cases late <;> simp [lagEnd,radiusR,avgTau] <;> positivity
  have hm : 0<max r (coreRadius δ N) := hr.trans_le (le_max_left _ _)
  have he : shellU δ N r*shellMass δ N late r = lagEnd δ N late*r*(r/(max r (coreRadius δ N)))^2 := by
    unfold shellU shellMass charge; field_simp
  rw [he]
  have hrat : 0≤r/max r (coreRadius δ N) := by positivity
  have hrat1 : r/max r (coreRadius δ N)≤1 := (div_le_one hm).2 (le_max_left _ _)
  have hsq : (r/max r (coreRadius δ N))^2≤1 := by nlinarith only [hrat,hrat1,mul_le_mul_of_nonneg_left hrat1 hrat]
  calc _ ≤ lagEnd δ N late*r := mul_le_of_le_one_right (by positivity) hsq
    _ ≤ _ := mul_le_mul hlag hrR hr.le (by unfold avgTau;positivity)

end RepulsiveChaos.RestartRest
