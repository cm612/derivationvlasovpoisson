module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S3Shift.InverseAux
public import CoulombCutoff.Long.S3Shift.RowsBAux

/-!
# Auxiliary lemmas for the derivative part of the domination (rev3 §3.2, L956-958, B.3.3)

Pieces of the proof of `shift_domination_deriv`:

* `field_lip_long`: on `|σ| ≤ m` the self-consistent field is `L_f`-Lipschitz with `L_f m² ≤ 1/4`
  (`N ≥ N₀`);
* `flow_vel_lip`, `flow_pos_lip`: for `s ∈ [0, m]`, `|x_{-s}(x, v) - x_{-s}(x, v')| ≤ 2 s |v - v'|`
  and `|x_{-s}(x, v) - x_{-s}(x', v)| ≤ 2 |x - x'|` (`visit_core_two`);
* `dPair_sub_le`: deterministic comparison of `d_{ik}` for two relative paths at distance
  `≤ a ≤ ε/8`: `|d̃ - d| ≤ (16 L_χ + 27) max(1, |C₀|) a J^{(1)}/m`, `J^{(1)}` the `J_{ik}` with
  `C = 1` (local Lipschitz bound of `K^m`, `AvgCtx.shiftK_local_lip`);
* `norm_fderiv_le_of_lip_near`: a map that is `K`-Lipschitz near `u₀` has `‖fderiv‖ ≤ K` at `u₀`.

Main declarations: `dPair_sub_le`, `flow_vel_lip`, `flow_pos_lip`, `norm_fderiv_le_of_lip_near`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- A map that is `K`-Lipschitz at `u₀` on a neighbourhood has operator norm of `fderiv` at most
`K`. -/
theorem norm_fderiv_le_of_lip_near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {u₀ : E} {r K : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (h : ∀ u, ‖u - u₀‖ ≤ r → ‖G u - G u₀‖ ≤ K * ‖u - u₀‖) :
    ‖fderiv ℝ G u₀‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ G u₀
  · refine hd.hasFDerivAt.le_of_lip' hK ?_
    filter_upwards [Metric.closedBall_mem_nhds u₀ hr] with u hu
    exact h u (by simpa [dist_eq_norm] using hu)
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; exact hK

/-- Uniform Lipschitz bound of the field on the window `|σ| ≤ m`, with `L_f m² ≤ 1/4`. -/
theorem field_lip_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ Lf : ℝ, 0 ≤ Lf ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      Lf * mLong β κ N ^ 2 ≤ 1 / 4 ∧
      ∀ σ ∈ Set.Icc (-mLong β κ N) (mLong β κ N), ∀ x y : Pos,
        ‖selfField ω f (t + σ) x - selfField ω f (t + σ) y‖ ≤ Lf * ‖x - y‖ := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hD.sign T hD.time_pos W n fin hD.datum
  set Lf : ℝ := |C1| with hLf
  have hL0 : 0 ≤ Lf := abs_nonneg _
  obtain ⟨N₀, hN₀⟩ := eventually_mLong_le hD.beta_mem hD.kappa_mem
    (show (0 : ℝ) < 1 / (4 * (Lf + 1)) by positivity)
  refine ⟨Lf, hL0, max N₀ 1, ?_⟩
  intro f φ hsol N hN t ht
  have hVB := hV f hsol.solution hsol.initial φ hsol.characteristic
  have hNp : (0 : ℝ) < N := by
    have : 1 ≤ N := (le_max_right _ _).trans hN
    exact_mod_cast this
  set m := mLong β κ N with hmd
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hmδ : m ≤ 1 / (4 * (Lf + 1)) := hN₀ N ((le_max_left _ _).trans hN)
  refine ⟨?_, ?_⟩
  · have h1 : m * (4 * (Lf + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hmδ
    have hm1 : m ≤ 1 := hmδ.trans (by rw [div_le_one (by positivity)]; linarith)
    nlinarith
  · intro σ hσ x y
    have hmem : t + σ ∈ Set.Icc (-1 : ℝ) (T + 1) := by
      have hm1 : m ≤ 1 := hmδ.trans (by rw [div_le_one (by positivity)]; linarith)
      exact ⟨by linarith [ht.1, hσ.1], by linarith [ht.2, hσ.2]⟩
    have hd : Differentiable ℝ (selfField ω f (t + σ)) :=
      (hVB.field_contDiff _ hmem).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f (t + σ))
      (s := Set.univ) (C := Lf) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le _ hmem x).trans (le_abs_self C1))
      convex_univ (Set.mem_univ _) (Set.mem_univ _)

/-- `|x_{-s}(x, v) - x_{-s}(x, v')| ≤ 2 s |v - v'|` for `s ∈ [0, m]` (`L_f m² ≤ 1/4`). -/
theorem flow_vel_lip {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ) {t Lf m : ℝ}
    (hL : 0 ≤ Lf) (hLm : Lf * m ^ 2 ≤ 1 / 4)
    (hLip : ∀ σ ∈ Set.Icc (-m) m, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + σ) x - selfField c.ω c.f (t + σ) y‖ ≤ Lf * ‖x - y‖)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) m) (x v v' : Pos) :
    ‖(c.pathAt t (-s) (x, v)).1 - (c.pathAt t (-s) (x, v')).1‖ ≤ 2 * s * ‖v - v'‖ := by
  refine AvgCtx.pathAt_fst_sub_le hchar hL hs.1 ?_ ?_ x v v' (σ := -s) ⟨le_refl _, by linarith [hs.1]⟩
  · have : s ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    nlinarith
  · intro σ hσ x y
    exact hLip σ ⟨by linarith [hσ.1, hs.2], by linarith [hσ.2, hs.2]⟩ x y

/-- `|x_{-s}(x, v) - x_{-s}(x', v)| ≤ 2 |x - x'|` for `s ∈ [0, m]` (`L_f m² ≤ 1/4`). -/
theorem flow_pos_lip {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ) {t Lf m : ℝ}
    (hL : 0 ≤ Lf) (hm : 0 ≤ m) (hLm : Lf * m ^ 2 ≤ 1 / 4)
    (hLip : ∀ σ ∈ Set.Icc (-m) m, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + σ) x - selfField c.ω c.f (t + σ) y‖ ≤ Lf * ‖x - y‖)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) m) (x x' v : Pos) :
    ‖(c.pathAt t (-s) (x, v)).1 - (c.pathAt t (-s) (x', v)).1‖ ≤ 2 * ‖x - x'‖ := by
  have hRd : ∀ s, HasDerivAt (fun s => c.relPos t s (x, v) (x', v))
      (c.relVel t s (x, v) (x', v)) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).1.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).1
  have hWd : ∀ s, HasDerivAt (fun s => c.relVel t s (x, v) (x', v))
      (selfField c.ω c.f (t + s) (c.pathAt t s (x, v)).1 -
        selfField c.ω c.f (t + s) (c.pathAt t s (x', v)).1) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).2.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t _ s).2
  obtain ⟨M, hM1, hM2, -, -⟩ := visit_core_two _ _ _ Lf m hL hm hLm hRd hWd
    (fun s hs => hLip s hs _ _)
  have hR0 : c.relPos t 0 (x, v) (x', v) = x - x' := by
    rw [AvgCtx.relPos_zero_char hchar]
  have hW0 : c.relVel t 0 (x, v) (x', v) = 0 := by
    simp [AvgCtx.relVel, AvgCtx.pathAt, hchar.self]
  rw [hR0, hW0, norm_zero, mul_zero, add_zero] at hM2
  calc ‖(c.pathAt t (-s) (x, v)).1 - (c.pathAt t (-s) (x', v)).1‖ =
        ‖c.relPos t (-s) (x, v) (x', v)‖ := rfl
    _ ≤ M := hM1 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    _ ≤ 2 * ‖x - x'‖ := hM2

/-- **Comparison of `d_{ik}` along two relative paths at distance `≤ a ≤ ε/8`** (rev3 L956-958;
B.3.3): `|d̃ - d| ≤ (16 L_χ + 27) max(1, |C₀|) (a/m) J^{(1)}`, `J^{(1)}` the `J_{ik}` of the
original pair with `C = 1`. Route: `AvgCtx.shiftK_local_lip` where `|R| ≤ 4m - ε`, and the
vanishing of `K^m` for `|R|, |R̃| ≥ 2m` elsewhere. -/
theorem dPair_sub_le {c : AvgCtx} (hχ : IsCutoffProfile c.χ) {Lχ : ℝ} (hLχ0 : 0 ≤ Lχ)
    (hLχ : ∀ x y, |c.χ x - c.χ y| ≤ Lχ * |x - y|) {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (hω : |ω| ≤ 1) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (hεm : ε ≤ m) (N : ℕ) (t : ℝ) (P P' Q Q' : Phase)
    (hc : Continuous fun s : ℝ => c.relPos t (-s) P P')
    (hc' : Continuous fun s : ℝ => c.relPos t (-s) Q Q') {a : ℝ} (ha : a ≤ ε / 8)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖c.relPos t (-s) Q Q' - c.relPos t (-s) P P'‖ ≤ a) :
    ‖c.dPair Kε N m t Q Q' - c.dPair Kε N m t P P'‖ ≤
      (16 * Lχ + 27) * max 1 |C₀| / m * a * c.jPair 1 ε N m t P P' := by
  set Kc : ℝ := (16 * Lχ + 27) * max 1 |C₀| with hKc
  have hCm0 : 0 < max 1 |C₀| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKc0 : 0 < Kc := by positivity
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hd 0 ⟨le_rfl, hm.le⟩)
  set R : ℝ → Pos := fun s => c.relPos t (-s) P P' with hR
  set Rt : ℝ → Pos := fun s => c.relPos t (-s) Q Q' with hRt
  set q : ℝ → ℝ := fun s => if ‖R s‖ ≤ 4 * m then (ε + ‖R s‖) ^ (-(3 : ℝ)) else 0 with hq
  have hq0 : ∀ s, 0 ≤ q s := fun s => by
    simp only [hq]; split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hχc : Continuous c.χ := hχ.contDiff.continuous
  have hKcont : Continuous Kε := by
    have : LipschitzWith (Real.toNNReal (C₀ * (ε ^ 3)⁻¹)) Kε :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        refine (hK.lipschitz x y).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact this.continuous
  have hfc : ∀ Rj : ℝ → Pos, Continuous Rj →
      Continuous fun s => (1 - s / m) • c.shiftK Kε m (Rj s) := fun Rj hRj =>
    (continuous_const.sub (continuous_id.div_const m)).smul
      ((hχc.comp (hRj.norm.div_const m)).smul (hKcont.comp hRj))
  have hvan : ∀ x : Pos, 2 * m ≤ ‖x‖ → c.shiftK Kε m x = 0 := fun x hx => by
    simp only [AvgCtx.shiftK]
    rw [hχ.eq_zero _ (by rw [le_div_iff₀ hm]; linarith), zero_smul]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖(1 - s / m) • c.shiftK Kε m (Rt s) - (1 - s / m) • c.shiftK Kε m (R s)‖ ≤ Kc * a * q s := by
    intro s hs
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by rw [sub_nonneg, div_le_one hm]; exact hs.2)]
    have h1s : 1 - s / m ≤ 1 := by have : 0 ≤ s / m := div_nonneg hs.1 hm.le; linarith
    refine (mul_le_of_le_one_left (norm_nonneg _) h1s).trans ?_
    have hds := hd s hs
    have hr0 := norm_nonneg (R s)
    have hq' := hq0 s
    have hsub1 := norm_sub_norm_le (R s) (Rt s)
    rw [norm_sub_rev] at hsub1
    have hRHS : 0 ≤ Kc * a * q s := by positivity
    by_cases hr : ‖R s‖ ≤ 4 * m
    · by_cases hr2 : ε + ‖R s‖ ≤ 4 * m
      · have hab : ‖R s - Rt s‖ ≤ ε / 2 := by
          rw [norm_sub_rev]; linarith
        have hloc := c.shiftK_local_lip hχ hLχ0 hLχ hK hω hε hm hab hr2
        have hqs : q s = ((ε + ‖R s‖) ^ 3)⁻¹ := by
          simp only [hq, hr, ite_true]
          rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        rw [hqs]
        calc ‖c.shiftK Kε m (Rt s) - c.shiftK Kε m (R s)‖
            = ‖c.shiftK Kε m (R s) - c.shiftK Kε m (Rt s)‖ := norm_sub_rev _ _
          _ ≤ Kc * ‖R s - Rt s‖ / (ε + ‖R s‖) ^ 3 := hloc
          _ ≤ Kc * a / (ε + ‖R s‖) ^ 3 := by
              gcongr
              rw [norm_sub_rev]; exact hds
          _ = Kc * a * ((ε + ‖R s‖) ^ 3)⁻¹ := by rw [div_eq_mul_inv]
      · rw [not_le] at hr2
        have e1 : c.shiftK Kε m (R s) = 0 := hvan _ (by linarith)
        have e2 : c.shiftK Kε m (Rt s) = 0 := hvan _ (by linarith)
        rw [e1, e2, sub_zero, norm_zero]; exact hRHS
    · rw [not_le] at hr
      have e1 : c.shiftK Kε m (R s) = 0 := hvan _ (by linarith)
      have e2 : c.shiftK Kε m (Rt s) = 0 := hvan _ (by linarith)
      rw [e1, e2, sub_zero, norm_zero]; exact hRHS
  have hint : ‖∫ s in (0 : ℝ)..m, ((1 - s / m) • c.shiftK Kε m (Rt s) -
        (1 - s / m) • c.shiftK Kε m (R s))‖ ≤ ∫ s in (0 : ℝ)..m, Kc * a * q s :=
    intervalIntegral.norm_integral_le_of_norm_le hm.le
      (Filter.Eventually.of_forall fun s hs => hpt s ⟨hs.1.le, hs.2⟩)
      ((intervalIntegrable_ite_rpow hc hε (by norm_num : (0 : ℝ) ≤ 3) _ _).const_mul _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hfc Rt hc').intervalIntegrable _ _)
      ((hfc R hc).intervalIntegrable _ _)] at hint
  unfold AvgCtx.dPair AvgCtx.jPair
  rw [← smul_sub, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  calc (N : ℝ)⁻¹ * ‖(∫ s in (0 : ℝ)..m, (1 - s / m) • c.shiftK Kε m (Rt s)) -
        ∫ s in (0 : ℝ)..m, (1 - s / m) • c.shiftK Kε m (R s)‖
      ≤ (N : ℝ)⁻¹ * (Kc * a * ∫ s in (0 : ℝ)..m, q s) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by
        by_cases hN : (N : ℝ) = 0
        · simp [hN]
        · have hm0 : m ≠ 0 := hm.ne'
          simp only [hq, hR]
          field_simp

end CoulombCutoff
