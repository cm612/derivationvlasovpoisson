module

public import VPFPChaos.Tracking.H2.Close.StopTime
public import VPFPChaos.Tracking.H2.Close.StopEq

/-!
# H2 closing, step B4: structural facts on the stopping time

Before `ζ` the regularised path lies outside the space-time bad set; at `ζ` the bad set is
attained; the clamped field agrees with `E` on `[0,T]`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The clamped field is `E` on `[0,T]`. -/
lemma trkH2c_clamp_eq (T : ℝ) (E : ℝ → Pos → Pos) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    trkH2c_Eclamp T E t = E t := by
  funext x
  simp [trkH2c_Eclamp, max_eq_right ht.1, min_eq_right ht.2]

/-- On `[0,T]` the non-initial conditions may be read with the clamped field. -/
lemma trkH2c_bad_congr (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (Z : ℝ → Config n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    trkH2_bad φ m N b E Z t ↔ trkH2_bad φ m N b (trkH2c_Eclamp T E) Z t := by
  unfold trkH2_bad trkH2_c trkH2_D
  simp only [trkH2c_clamp_eq T E ht]

/-- A non-bad configuration is strictly separated by `N^{-4}`. -/
lemma trkH2c_sep_of_not_bad {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {t : ℝ} {z : Config n} (h : ¬ trkH2c_badAt φ m N b T E t z) :
    ∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖ := by
  intro i j hij
  by_contra hle
  push_neg at hle
  exact h (Or.inr (Or.inr (Or.inr ⟨i, j, hij, hle⟩)))

/-- A non-bad configuration has velocities below `N`. -/
lemma trkH2c_vel_of_not_bad {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {t : ℝ} {z : Config n} (h : ¬ trkH2c_badAt φ m N b T E t z) (i : Fin n) :
    ‖(z i).2‖ < N := by
  by_contra hle
  push_neg at hle
  exact h (Or.inr (Or.inl ⟨i, hle⟩))

/-- Before the stop, the regularised path is outside the space-time bad set, as long as the
initial restriction holds. -/
lemma trkH2c_notBad_of_lt {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {ν : ℝ} (hN : 0 < N) (hn : 0 < n) (hν : 0 < ν) {ρ : ℝ} (z0 : Config n)
    (w : Noise n) (hinit : trkH2_initOK N M0 (fun i : Fin n => (z0 i).1))
    {r : ℝ} (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN hn ν hν) n ρ (z0, w)) :
    ¬ trkH2c_badAt φ m N b T E r (trkH2c_R N n hN hn ν hν ρ z0 w r) := by
  intro hb
  have e1 : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr
  have hmem : trkH2c_Zc (trkH2c_I N n hN hn ν hν) n ρ r.toNNReal (z0, w) ∈
      trkH2c_Sset φ m N b M0 T E n z0 := by
    unfold trkH2c_Sset
    rw [if_pos hinit]
    have hZ : trkH2c_Zc (trkH2c_I N n hN hn ν hν) n ρ r.toNNReal (z0, w) =
        (r, trkH2c_R N n hN hn ν hν ρ z0 w r) := by
      unfold trkH2c_Zc trkX2_regSolProc trkH2c_R
      simp only [e1]
      rfl
    rw [hZ]
    exact hb
  have hle : trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN hn ν hν) n ρ (z0, w) ≤
      (r.toNNReal : ℝ≥0∞) := iInf₂_le (r.toNNReal) hmem
  exact (not_lt.2 hle) hlt

end VPFPChaos.Tracking.H2.Close
