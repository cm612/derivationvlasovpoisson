module

public import CoulombCutoff.Long.S5Paths.MultiplicityAux
public import CoulombCutoff.Long.S5Paths.Connectivity

@[expose] public section

namespace CoulombCutoff

/-- Labels outside the same initial component cannot share an edge. -/
theorem farImpulse_outside_distance {N : ℕ} (Z : Config N) (ρ : ℝ) (i j : Fin N)
    (h : ¬ (initialGraph Z ρ).Reachable i j) : ρ < phaseDist (Z i) (Z j) := by
  apply lt_of_not_ge
  intro hd
  apply h
  by_cases hij : i = j
  · subst j
    rfl
  · exact SimpleGraph.Adj.reachable (show (initialGraph Z ρ).Adj i j from ⟨hij, Or.inl hd⟩)

/-- When the marks are sufficiently separated, any actual near contact has speed
comparable to that initial phase distance, and the reference positions approach within
the actual contact radius plus both tracking errors. -/
theorem farImpulse_contact_from_marks {φ : ℝ → ℝ → Phase → Phase}
    {T Lip : ℝ} (hLip1 : 1 ≤ Lip)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖)
    (hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z) (hself : ∀ t z, φ t t z = z)
    {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {zi zj Zi Zj : Phase} {e b : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b)
    (hi : phaseDist Zi (φ t a zi) ≤ e) (hj : phaseDist Zj (φ t a zj) ≤ e)
    (hx : ‖Zi.1 - Zj.1‖ ≤ b) (hsep : 4 * Lip * (2 * e + b) ≤ phaseDist zi zj) :
    phaseDist zi zj / (4 * Lip) ≤ ‖Zi.2 - Zj.2‖ ∧
      ‖Zi.2 - Zj.2‖ ≤ (1 + 2 * Lip) * phaseDist zi zj ∧
      ‖(φ t a zi).1 - (φ t a zj).1‖ ≤ b + 2 * e := by
  have hp : 0 < Lip := by linarith
  obtain ⟨hfor, hinv⟩ := multAux_encounter_dist hLip hp.le hcomp hself ha ht hi hj
  have hactual : phaseDist Zi Zj ≤ b + ‖Zi.2 - Zj.2‖ := by
    unfold phaseDist
    exact add_le_add hx le_rfl
  have hvel : ‖Zi.2 - Zj.2‖ ≤ phaseDist Zi Zj := by
    unfold phaseDist
    exact le_add_of_nonneg_left (norm_nonneg _)
  have he' : 2 * e ≤ phaseDist zi zj := by
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * Lip by linarith) (by linarith : 0 ≤ 2 * e + b)
    linarith only [hh, hsep, hb]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (add_le_add (le_refl (2 * e)) hactual) (by positivity : 0 ≤ 2 * Lip)
    linarith only [hh, hinv, hsep]
  · linarith only [hfor, hvel, he']
  · have hjx : ‖Zj.1 - (φ t a zj).1‖ ≤ e :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hj
    have hix : ‖Zi.1 - (φ t a zi).1‖ ≤ e :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hi
    have hY : (φ t a zi).1 - (φ t a zj).1 =
        (Zi.1 - Zj.1) + ((Zj.1 - (φ t a zj).1) - (Zi.1 - (φ t a zi).1)) := by abel
    rw [hY]
    linarith only [norm_add_le (Zi.1 - Zj.1) ((Zj.1 - (φ t a zj).1) - (Zi.1 - (φ t a zi).1)),
      norm_sub_le (Zj.1 - (φ t a zj).1) (Zi.1 - (φ t a zi).1), hix, hjx, hx]

/-- The initial component threshold dominates any fixed multiple of the lowest
mid-speed scale, uniformly in the two allowed cutoff ranges. -/
theorem farImpulse_graph_margin {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (D : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, D * (lScale N ^ deltaPath * etaScale β N) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := lScale_rpow_eventually (e := 0.8) (by norm_num) (max D 0)
  refine ⟨max N₁ 2, fun N hN => ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL := one_lt_lScale (show 2 ≤ N by omega)
  have hL0 : 0 < lScale N := by linarith
  have hη : 0 < etaScale β N := by rw [etaScale_eq β (show 0 < N by omega)]; positivity
  have hq : 9.24 ≤ QExp β := by unfold QExp; linarith [hβ.2]
  have hgraph : lScale N ^ (-(8.4 : ℝ)) = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    unfold lScale
    rw [← Real.rpow_mul hn.le]
    congr 1
    norm_num
  calc
    _ ≤ max D 0 * (lScale N ^ deltaPath * etaScale β N) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ lScale N ^ (0.8 : ℝ) * (lScale N ^ deltaPath * etaScale β N) :=
      mul_le_mul_of_nonneg_right (hN₁ N (by omega)) (by positivity)
    _ = lScale N ^ ((0.8 : ℝ) + (deltaPath - QExp β)) := by
      rw [etaScale_eq β (show 0 < N by omega), ← Real.rpow_add hL0, ← Real.rpow_add hL0, sub_eq_add_neg]
    _ ≤ lScale N ^ (-(8.4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL.le (by unfold deltaPath; linarith)
    _ = _ := hgraph

/-- The local path windows cover the observation interval, with the clipped lengths
required by the actual path-scale definition. The last window in each block may be short. -/
theorem farImpulse_path_window_cover {T Δ H : ℝ} (hΔ : 0 < Δ) (hH : 0 < H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∃ q < ⌊T / Δ⌋₊ + 1, ∃ p < ⌈Δ / H⌉₊,
      let a := (q : ℝ) * Δ + (p : ℝ) * H
      let J := min H (min (((q : ℝ) + 1) * Δ - a) (T - a))
      (p : ℝ) * H < Δ ∧ a ≤ t ∧ t ≤ a + J ∧
        0 ≤ J ∧ J ≤ H ∧ a + J ≤ ((q : ℝ) + 1) * Δ ∧ a + J ≤ T := by
  let q := ⌊t / Δ⌋₊
  let r := t - (q : ℝ) * Δ
  let p := ⌊r / H⌋₊
  have hql : (q : ℝ) * Δ ≤ t := (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg ht.1 hΔ.le))
  have hqu : t < ((q : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (t / Δ))
  have hr0 : 0 ≤ r := sub_nonneg.mpr hql
  have hrΔ : r < Δ := by dsimp [r]; linarith only [hqu]
  have hpl : (p : ℝ) * H ≤ r := (le_div_iff₀ hH).mp (Nat.floor_le (div_nonneg hr0 hH.le))
  have hpu : r < ((p : ℝ) + 1) * H := (div_lt_iff₀ hH).mp (Nat.lt_floor_add_one (r / H))
  have hpΔ : (p : ℝ) * H < Δ := hpl.trans_lt hrΔ
  refine ⟨q, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hΔ.le)),
    p, Nat.lt_ceil.2 ((lt_div_iff₀ hH).2 hpΔ), ?_⟩
  let a := (q : ℝ) * Δ + (p : ℝ) * H
  let J := min H (min (((q : ℝ) + 1) * Δ - a) (T - a))
  have hat : a ≤ t := by dsimp [a, r] at *; linarith only [hpl]
  have htime : t - a ≤ J := by
    refine le_min ?_ (le_min ?_ ?_)
    · dsimp [a, r] at *; linarith only [hpu]
    · linarith only [hqu]
    · linarith only [ht.2]
  have hJ0 : 0 ≤ J := (sub_nonneg.mpr hat).trans htime
  exact ⟨hpΔ, hat, by linarith only [htime], hJ0, min_le_left _ _,
    by linarith only [(min_le_right H _).trans (min_le_left (((q : ℝ) + 1) * Δ - a) (T - a))],
    by linarith only [(min_le_right H _).trans (min_le_right (((q : ℝ) + 1) * Δ - a) (T - a))]⟩

/-- Each speed contributes only a bounded total window weight: the number of local windows
times H is bounded uniformly in H≤1. -/
theorem farImpulse_path_window_weight {T Δ H : ℝ} (hT : 0 ≤ T) (hΔ : 0 < Δ)
    (hH : 0 < H) (hH1 : H ≤ 1) :
    ((⌊T / Δ⌋₊ + 1 : ℕ) : ℝ) * (⌈Δ / H⌉₊ : ℝ) * H ≤ (T / Δ + 1) * (Δ + 1) := by
  have hq := Nat.floor_le (div_nonneg hT hΔ.le)
  have hp := Nat.ceil_lt_add_one ((div_pos hΔ hH).le)
  have hp' : (⌈Δ / H⌉₊ : ℝ) * H ≤ Δ + 1 := by
    have hh := mul_le_mul_of_nonneg_right hp.le hH.le
    rw [add_mul, div_mul_cancel₀ _ hH.ne', one_mul] at hh
    exact hh.trans (add_le_add le_rfl hH1)
  rw [mul_assoc, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul (add_le_add hq le_rfl) hp' (by positivity) (by positivity)

end CoulombCutoff
