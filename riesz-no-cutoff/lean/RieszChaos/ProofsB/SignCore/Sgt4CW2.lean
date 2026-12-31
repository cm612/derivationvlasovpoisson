module

public import RieszChaos.ProofsB.SignCore.Sgt4CP
public import RieszChaos.ProofsB.SignCore.Sgt4CK
public import RieszChaos.ProofsB.SignCore.Sgt4CW

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The velocity-integrated weight of each kind of edge. -/
noncomputable def sgt4c_W (r : ScalesRow) (N : ℕ) (V : ℝ) (Wl : ℝ≥0∞) :
    SgtKind → Pos → Pos → ℝ≥0∞
  | .visit, u, v => ENNReal.ofReal (5400 * signM r N) * cut_forest_speed r N V (u - v)
  | .potential _ S, _, _ => ∫⁻ y, S y
  | .link, _, _ => Wl

/-- The cost of each kind of edge in the joint bound. -/
noncomputable def sgt4c_Kk (r : ScalesRow) (N : ℕ) (V : ℝ) (ν : Measure Pos) (c₀ Wl : ℝ≥0∞) :
    SgtKind → ℝ≥0∞
  | .visit => ENNReal.ofReal (5400 * signM r N) * cut_forest_speed_cost r V c₀ (ν univ)
  | .potential _ S => (∫⁻ y, S y) * ν univ
  | .link => ν univ * Wl

theorem sgt4c_w_meas (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (V : ℝ) (L : Pos → ℝ≥0∞)
    (hL : Measurable L) (k : SgtKind) (hk : ∀ t S, k = SgtKind.potential t S → Measurable S)
    (u v : Pos) : Measurable (sgt4c_w r N V L k u v) := by
  cases k with
  | visit => exact (cut_forest_switch_meas r hN V v u).comp measurable_neg
  | potential t S => exact hk t S rfl
  | link => exact hL

theorem sgt4c_W_meas (r : ScalesRow) (N : ℕ) (V : ℝ) (Wl : ℝ≥0∞) (k : SgtKind) :
    Measurable (fun p : Pos × Pos => sgt4c_W r N V Wl k p.1 p.2) := by
  cases k with
  | visit =>
    exact measurable_const.mul ((cut_forest_speed_meas r N V).comp (measurable_fst.sub measurable_snd))
  | potential t S => exact measurable_const
  | link => exact measurable_const

theorem sgt4c_hle {r : ScalesRow} (hr : IsSignScaleRow r) {N : ℕ} (hN : 1 ≤ N) (V : ℝ)
    (L : Pos → ℝ≥0∞) (Wl : ℝ≥0∞) (hLint : (∫⁻ y, L y) ≤ Wl) (k : SgtKind) (u v : Pos) :
    (∫⁻ y, sgt4c_w r N V L k u v y) ≤ sgt4c_W r N V Wl k u v := by
  cases k with
  | visit => exact sgt4c_visit_integral hr hN V u v
  | potential t S => exact le_rfl
  | link => exact hLint

theorem sgt4c_hK {r : ScalesRow} (hr : IsSignScaleRow r) {N : ℕ} (hN : 1 ≤ N) {V : ℝ}
    (hV : 0 ≤ V) (ν : Measure Pos) {c₀ : ℝ≥0∞} (hν : ν ≤ c₀ • (volume : Measure Pos))
    (Wl : ℝ≥0∞) (k : SgtKind) (u : Pos) :
    (∫⁻ v, sgt4c_W r N V Wl k u v ∂ν) ≤ sgt4c_Kk r N V ν c₀ Wl k := by
  cases k with
  | visit =>
    have hm : Measurable (fun v : Pos => cut_forest_speed r N V (u - v)) :=
      (cut_forest_speed_meas r N V).comp (measurable_const.sub measurable_id)
    change (∫⁻ v, ENNReal.ofReal (5400 * signM r N) * cut_forest_speed r N V (u - v) ∂ν) ≤ _
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul_of_nonneg_left (cut_forest_speed_integral hr hN ν hν hV u) bot_le
  | potential t S => exact (lintegral_const _).le
  | link =>
    change (∫⁻ v, Wl ∂ν) ≤ ν univ * Wl
    rw [lintegral_const, mul_comm]

theorem sgt4c_Kk_le (r : ScalesRow) (N : ℕ) (x : ℝ) (hx : 1 ≤ x) (ν : Measure Pos)
    (c₀ Wl : ℝ≥0∞) (hs : 0 ≤ signM r N) (Av : ℝ≥0∞)
    (hAv : ENNReal.ofReal (5400 * signM r N) * cut_forest_speed_cost r (2 * x) c₀ (ν univ) ≤
      Av * ENNReal.ofReal x * ENNReal.ofReal (signM r N))
    (Kl : ℝ) (hKl : 0 ≤ Kl) (hX : 0 ≤ G.linkD r N * signH r N ^ 2 / N)
    (hWl : Wl = ENNReal.ofReal (Kl * x * (G.linkD r N * signH r N ^ 2 / N)))
    (A : ℝ≥0∞) (hA1 : Av ≤ A) (hA2 : ν univ ≤ A) (hA3 : ν univ * ENNReal.ofReal Kl ≤ A)
    (k : SgtKind) :
    sgt4c_Kk r N (2 * x) ν c₀ Wl k ≤ A * ENNReal.ofReal x * sgtCost r N k := by
  have hxr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx
  cases k with
  | visit =>
    change ENNReal.ofReal (5400 * signM r N) * cut_forest_speed_cost r (2 * x) c₀ (ν univ) ≤
      A * ENNReal.ofReal x * ENNReal.ofReal (signM r N)
    exact hAv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 bot_le) bot_le)
  | potential t S =>
    change (∫⁻ y, S y) * ν univ ≤ A * ENNReal.ofReal x * (∫⁻ y, S y)
    rw [mul_comm]
    calc ν univ * (∫⁻ y, S y) ≤ A * (∫⁻ y, S y) := mul_le_mul_of_nonneg_right hA2 bot_le
      _ ≤ A * ENNReal.ofReal x * (∫⁻ y, S y) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left bot_le hxr) bot_le
  | link =>
    change ν univ * Wl ≤ A * ENNReal.ofReal x * ENNReal.ofReal (G.linkD r N * signH r N ^ 2 / N)
    rw [hWl, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hKl]
    calc ν univ * (ENNReal.ofReal Kl * ENNReal.ofReal x * ENNReal.ofReal (G.linkD r N * signH r N ^ 2 / N))
        = (ν univ * ENNReal.ofReal Kl) * ENNReal.ofReal x *
          ENNReal.ofReal (G.linkD r N * signH r N ^ 2 / N) := by ring
      _ ≤ A * ENNReal.ofReal x * ENNReal.ofReal (G.linkD r N * signH r N ^ 2 / N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA3 bot_le) bot_le

end RieszChaos.ProofsB
