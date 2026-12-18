module

public import CoulombCutoff.Long.S5Paths.Impulse
public import CoulombCutoff.Long.S5Paths.PathtubeAux

/-!
# rev3 §5.2: the path tube estimate (`eq:pathtube`, node B.5.5)

Realises `eq:pathtube` (rev3 L1642-1655): on an interval `J` of length at most `C H`, fix `z` and a
path `e` starting at zero with Lipschitz constant at most `C η`.  For an independent mark `z'` with
the reference law at the start, `W ≥ η` and `l ≲ H W`,
`ℙ(d(z, z') ≤ C W, min_{s∈J} |x_s(z) + e(s) - x_s(z')| ≤ l) ≲ H W min(W³, 1) l²`.
Proof: relative speeds are `O(W)`; a mesh of step `l/W` suffices; the spatial and phase densities give
the result at each mesh point with the balls enlarged.

Lean form: the start is any time `t_0 ∈ [0, T]` (global start `t_0 = 0`, local starts at deterministic
times), the reference law at the start is `μ_{t_0} = g_{t_0} dz`, `x_s(z) = refPos φ t_0 s z`; all the
constants `C` of the printed statement are one comparison constant `Cp ≥ 1` (given first) and
`≲` is a constant `C` chosen after `Cp` and before `f, N, K_ε`.
Differs from the paper: the interval is `[0, L_J]` in elapsed time with `L_J ≤ Cp H`, `t_0 + L_J ≤ T`;
the hypothesis `H ≤ 1` is added (all uses of the paper have `H ≤ 1`: global `H = 1`, local
`H = R/min(U,1) ≤ 1` since `U ≥ R`); the path `e` is `Cp η`-Lipschitz as `|e(s) - e(s')| ≤ Cp η |s - s'|`.

Main declarations: `PathtubeStatement`, `pathtube_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- **`eq:pathtube`** (rev3 L1642-1655; B.5.5); see the module docstring. -/
def PathtubeStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cp : ℝ, 1 ≤ Cp → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε →
    ∀ t₀ ∈ Set.Icc (0 : ℝ) T, ∀ H LJ Wsp l : ℝ, 0 < H → H ≤ 1 → 0 ≤ LJ → LJ ≤ Cp * H →
      t₀ + LJ ≤ T → etaScale β N ≤ Wsp → 0 < l → l ≤ Cp * H * Wsp →
    ∀ z : Phase, ∀ e : ℝ → Pos, e 0 = 0 →
      (∀ s s', ‖e s - e s'‖ ≤ Cp * etaScale β N * |s - s'|) →
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t₀
          {z' | phaseDist z z' ≤ Cp * Wsp ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ t₀ s z + e s - refPos φ t₀ s z'‖ ≤ l} ≤
        ENNReal.ofReal (C * H * Wsp * min (Wsp ^ 3) 1 * l ^ 2)

/-- The per-mesh-point bound: the box mass is `≤ K₁ l³ min(W³, 1)`. -/
theorem pathtube_box_const {G R Lip Cp W l : ℝ} (hG : 0 ≤ G) (hR : 0 ≤ R) (hLip : 0 ≤ Lip)
    (hCp : 1 ≤ Cp) (hW : 0 < W) (hl : 0 < l) :
    (ENNReal.ofReal ((2 * l) ^ 3) * volume (ball (0 : Pos) 1)) *
        min (ENNReal.ofReal G * (ENNReal.ofReal ((Lip * Cp * W) ^ 3) * volume (ball (0 : Pos) 1)))
          (ENNReal.ofReal R) ≤
      ENNReal.ofReal ((8 * (volume (ball (0 : Pos) 1)).toReal *
        ((volume (ball (0 : Pos) 1)).toReal * G * (Lip * Cp) ^ 3 + R)) * l ^ 3 * min (W ^ 3) 1) := by
  set c : ℝ := (volume (ball (0 : Pos) 1)).toReal with hc
  have hU : volume (ball (0 : Pos) 1) = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  rw [hU]
  have hLC : 0 ≤ Lip * Cp := by positivity
  rcases le_or_gt W 1 with hW1 | hW1
  · calc _ ≤ (ENNReal.ofReal ((2 * l) ^ 3) * ENNReal.ofReal c) *
          (ENNReal.ofReal G * (ENNReal.ofReal ((Lip * Cp * W) ^ 3) * ENNReal.ofReal c)) :=
        mul_le_mul_right (min_le_left _ _) _
      _ = ENNReal.ofReal ((2 * l) ^ 3 * c * (G * ((Lip * Cp * W) ^ 3 * c))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hm : min (W ^ 3) 1 = W ^ 3 := min_eq_left (pow_le_one₀ hW.le hW1)
        rw [hm]
        have e : (2 * l) ^ 3 * c * (G * ((Lip * Cp * W) ^ 3 * c)) =
            8 * c * (c * G * (Lip * Cp) ^ 3) * l ^ 3 * W ^ 3 := by ring
        have h0 : 0 ≤ 8 * c * R * l ^ 3 * W ^ 3 := by positivity
        rw [e]; nlinarith [h0]
  · calc _ ≤ (ENNReal.ofReal ((2 * l) ^ 3) * ENNReal.ofReal c) * ENNReal.ofReal R :=
        mul_le_mul_right (min_le_right _ _) _
      _ = ENNReal.ofReal ((2 * l) ^ 3 * c * R) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hm : min (W ^ 3) 1 = 1 := min_eq_right (one_le_pow₀ hW1.le)
        rw [hm]
        have : 0 ≤ l ^ 3 * (c * c * G * (Lip * Cp) ^ 3) := by positivity
        nlinarith [mul_nonneg hc0 (pow_nonneg hl.le 3), this]

/-- rev3 `eq:pathtube` (L1642-1655; B.5.5).  Route: relative speeds `≤ Lip Cp W` (flow Lipschitz),
a mesh of step `l/(K W)` on `[0, L_J]` (`≤ L_J K W/l + 2` points), at each mesh point the event
lies in a box `|x_s(z') - y| ≤ 2 l`, `|v_s(z') - v_s(z)| ≤ Lip Cp W`, whose `μ_{t₀}`-mass is
`≲ l³ min(W³, 1)` (`pathAux_box_le`: volume preservation, bounded density and bounded spatial
density); the exponent count `(H W/l + 1) l³ min ≲ H W l² min` uses `l ≤ Cp H W`. -/
theorem pathtube_bound : PathtubeStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Cp hCp
  obtain ⟨G, R, Lip, hG0, hR0, hLip0, hcon⟩ := pathAux_consts hP
  set c₃ : ℝ := (volume (ball (0 : Pos) 1)).toReal with hc₃
  set K : ℝ := Lip * Cp + Cp with hK
  set K₁ : ℝ := 8 * c₃ * (c₃ * G * (Lip * Cp) ^ 3 + R) with hK₁
  have hc₃0 : 0 ≤ c₃ := ENNReal.toReal_nonneg
  have hCp0 : 0 < Cp := by linarith
  have hK1 : Cp ≤ K := by nlinarith [mul_nonneg hLip0 hCp0.le]
  have hK0 : 0 < K := by linarith
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ * (Cp * K + 2 * Cp), ?_⟩
  intro f φ N Kε hS t₀ ht₀ H LJ Wsp l hH hH1 hLJ0 hLJ hTJ hη hl hlW z e he0 heL
  obtain ⟨hGd, hRd, hLipf⟩ := hcon f φ N Kε hS
  have hω := hP.ω_mem
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hWpos : 0 < Wsp := by
    by_contra hcon'
    push Not at hcon'
    nlinarith [mul_nonneg hCp0.le hH.le]
  set δ : ℝ := l / (K * Wsp) with hδ
  have hδ0 : 0 < δ := by positivity
  have hKWδ : K * Wsp * δ = l := by rw [hδ]; field_simp
  set m : ℕ := ⌈LJ / δ⌉₊ with hm
  have hTt₀ : t₀ ∈ Set.Icc (0 : ℝ) T := ht₀
  -- the mesh points
  have hmesh : ∀ k : ℕ, (k : ℝ) * δ ≤ LJ → t₀ + (k : ℝ) * δ ∈ Set.Icc (0 : ℝ) T := fun k hk =>
    ⟨by have := ht₀.1; have : 0 ≤ (k : ℝ) * δ := by positivity
        linarith, by linarith [ht₀.2]⟩
  -- the event is covered by the mesh sets
  set E : Set Phase := {z' | phaseDist z z' ≤ Cp * Wsp ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
    ‖refPos φ t₀ s z + e s - refPos φ t₀ s z'‖ ≤ l} with hE
  set Ek : ℕ → Set Phase := fun k => {z' | (k : ℝ) * δ ≤ LJ ∧ ‖refPos φ t₀ (k * δ) z' -
      (refPos φ t₀ (k * δ) z + e (k * δ))‖ ≤ 2 * l ∧
      ‖refVel φ t₀ (k * δ) z' - refVel φ t₀ (k * δ) z‖ ≤ Lip * Cp * Wsp} with hEk
  have hcover : E ⊆ ⋃ k ∈ Finset.range (m + 1), Ek k := by
    rintro z' ⟨hd, s, hs, hz'⟩
    set k : ℕ := ⌊s / δ⌋₊ with hk
    have hk1 : (k : ℝ) * δ ≤ s := by
      have := Nat.floor_le (show 0 ≤ s / δ from div_nonneg hs.1 hδ0.le)
      rw [le_div_iff₀ hδ0] at this; exact this
    have hk2 : s - (k : ℝ) * δ ≤ δ := by
      have := Nat.lt_floor_add_one (s / δ)
      rw [div_lt_iff₀ hδ0] at this; nlinarith
    have hkm : k ≤ m :=
      (Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hδ0.le)).trans (Nat.floor_le_ceil _)
    have hkLJ : (k : ℝ) * δ ≤ LJ := hk1.trans hs.2
    have hk0 : 0 ≤ (k : ℝ) * δ := by positivity
    have hk01 : (k : ℝ) * δ ∈ Set.Icc (0 : ℝ) LJ := ⟨hk0, hkLJ⟩
    have hrel := pathAux_relpos_le hS.char ht₀.1 hTJ hLipf hd hk01 hs hLip0
    have hv := pathAux_relvel_le (φ := φ) ht₀.1 hTJ hLipf hd hk01 hLip0
    have hss : ‖s - (k : ℝ) * δ‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hk2
    have hee : ‖e s - e ((k : ℝ) * δ)‖ ≤ Cp * Wsp * δ := by
      refine (heL s ((k : ℝ) * δ)).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left hη hCp0.le)
        (by rwa [Real.norm_eq_abs] at hss) (abs_nonneg _) (by positivity)
    have hsum : Lip * (Cp * Wsp) * δ + Cp * Wsp * δ = l := by rw [← hKWδ, hK]; ring
    rw [Set.mem_iUnion₂]
    refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hkm), hkLJ, ?_, ?_⟩
    · have hrel' : ‖(refPos φ t₀ s z' - refPos φ t₀ s z) -
          (refPos φ t₀ ((k : ℝ) * δ) z' - refPos φ t₀ ((k : ℝ) * δ) z)‖ ≤
          Lip * (Cp * Wsp) * δ := hrel.trans (mul_le_mul_of_nonneg_left hss (by positivity))
      have hid : refPos φ t₀ ((k : ℝ) * δ) z' - (refPos φ t₀ ((k : ℝ) * δ) z + e ((k : ℝ) * δ)) =
          -(refPos φ t₀ s z + e s - refPos φ t₀ s z') -
            ((refPos φ t₀ s z' - refPos φ t₀ s z) -
              (refPos φ t₀ ((k : ℝ) * δ) z' - refPos φ t₀ ((k : ℝ) * δ) z)) +
            (e s - e ((k : ℝ) * δ)) := by abel
      show ‖refPos φ t₀ ((k : ℝ) * δ) z' - (refPos φ t₀ ((k : ℝ) * δ) z + e ((k : ℝ) * δ))‖ ≤ 2 * l
      rw [hid]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hee).trans ?_)
      rw [norm_neg]
      linarith
    · show ‖refVel φ t₀ ((k : ℝ) * δ) z' - refVel φ t₀ ((k : ℝ) * δ) z‖ ≤ Lip * Cp * Wsp
      rw [mul_assoc]; exact hv
  have hterm : ∀ k ∈ Finset.range (m + 1), vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t₀ (Ek k) ≤
      ENNReal.ofReal (K₁ * l ^ 3 * min (Wsp ^ 3) 1) := by
    intro k _
    by_cases hk : (k : ℝ) * δ ≤ LJ
    · have hbox := pathAux_box_le (ι := initialReference ϕ Cg W fin N) hω' hS.sol hS.char
        (g := referenceDensity ϕ Cg W fin φ N) (fun t z => rfl) hGd hRd (t₀ := t₀)
        (s := (k : ℝ) * δ) (hmesh k hk) (refPos φ t₀ ((k : ℝ) * δ) z + e ((k : ℝ) * δ))
        (refVel φ t₀ ((k : ℝ) * δ) z) (r := 2 * l) (ρ := Lip * Cp * Wsp) (by positivity)
        (by positivity)
      refine (measure_mono ?_).trans (hbox.trans (pathtube_box_const hG0 hR0 hLip0 hCp hWpos hl))
      rintro z' ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · have : Ek k = ∅ := by
        ext z'; simp only [hEk, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hk h.1
      rw [this, measure_empty]; exact bot_le
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm1 : (m : ℝ) < LJ / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hLJ0 hδ0.le)
  have hm2 : (m : ℝ) * δ < LJ + δ := by
    have := mul_lt_mul_of_pos_right hm1 hδ0
    rwa [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at this
  have hm3 : ((m : ℝ) + 1) * l ≤ (Cp * K + 2 * Cp) * H * Wsp := by
    have h4 := mul_lt_mul_of_pos_right hm2 (mul_pos hK0 hWpos)
    have e1 : (m : ℝ) * δ * (K * Wsp) = m * l := by rw [← hKWδ]; ring
    have e2 : (LJ + δ) * (K * Wsp) = LJ * (K * Wsp) + l := by rw [← hKWδ]; ring
    rw [e1, e2] at h4
    have h5 : LJ * (K * Wsp) ≤ Cp * H * (K * Wsp) :=
      mul_le_mul_of_nonneg_right hLJ (by positivity)
    have h6 : l ≤ Cp * H * Wsp := hlW
    nlinarith
  have hM0 : 0 ≤ min (Wsp ^ 3) 1 := le_min (by positivity) zero_le_one
  have hl2 : 0 ≤ l ^ 2 := by positivity
  calc ((m : ℝ) + 1) * (K₁ * l ^ 3 * min (Wsp ^ 3) 1)
      = K₁ * min (Wsp ^ 3) 1 * l ^ 2 * (((m : ℝ) + 1) * l) := by ring
    _ ≤ K₁ * min (Wsp ^ 3) 1 * l ^ 2 * ((Cp * K + 2 * Cp) * H * Wsp) :=
        mul_le_mul_of_nonneg_left hm3 (by positivity)
    _ = _ := by ring

end CoulombCutoff
