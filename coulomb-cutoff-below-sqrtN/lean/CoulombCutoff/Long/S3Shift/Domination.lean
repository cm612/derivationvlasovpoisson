module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S3Shift.DominationDerivAux
public import CoulombCutoff.Long.S3Shift.RowsBAux

/-!
# The domination `|d_{ik}| + m |A_{ik}| ≤ B_{ik}`, `|∇ d_{ik}| ≤ J_{ik}` (rev3 §3.2, `eq:d`)

Realises the domination claim of rev3 (L956-958, R3.3.3; node B.3.3), moved here from
`Defs.lean` (the proof of the derivative part needs `InverseAux.lean`, which imports `Defs.lean`;
the statements are unchanged): `shift_domination_deriv` (derivative part; flow Lipschitz bounds
`flow_vel_lip`, `flow_pos_lip` and the comparison `dPair_sub_le` of `DominationDerivAux.lean`)
and `shift_domination` (value part, `dPair_aPair_le`).

Main declarations: `shift_domination_deriv`, `shift_domination`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Derivative part of the domination** (rev3 L956-958, B.3.3): there are `C`, `N₀` such that
`|∇_v d_{ik}| + m |∇_x d_{ik}| ≤ J_{ik}` in either variable, with `m = mLong`, `ε = cutoffScale`.
Route (rev3 L956-958; rev4 A.S4.1 `dvFlow_approx`): `∂_{(x,v)} d = -(1/N) ∫₀^m (1 - s/m) DK^m(R_{-s})
∂_{(x,v)} R_{-s} ds`; the flow satisfies `|∂_v x_{-s}| ≤ 2 s`, `|∂_x x_{-s}| ≤ 2` for `s ≤ m`
(Gronwall for the variational equation, `|∇E| ≤ C` from `VPBoundsLong.fderiv_field_le`, as in
`AvgCtx.pathAt_antiLip_gen`); `K_ε` is only Lipschitz, so one works with the local Lipschitz bound
`|K^m(x) - K^m(y)| ≲ (ε + |x|)^{-3} |x - y|` for `|x - y| ≤ (ε + |x|)/2`, `|x| ≤ 4m` (from
`IsCutoffKernel` for `|x| < 2ε`, and the smoothness of `K` outside) and bounds `‖fderiv‖` by the
local Lipschitz constant at differentiability points (`fderiv = 0` elsewhere). The support of `K^m`
is `|x| ≤ 2m`, the indicator in `J_{ik}` is `|R| ≤ 4m`, which absorbs the perturbation of `R`.
RISK: high (flow derivative estimate and local Lipschitz bookkeeping). -/
theorem shift_domination_deriv :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∃ Cb : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      (let c := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t (z.1, v) z') z.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t (x, z.2) z') z.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z') ∧
        (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t z (z'.1, v)) z'.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t z (x, z'.2)) z'.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z')) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  obtain ⟨Lf, hLf0, N₁, hF⟩ := field_lip_long ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Lχ, hLχ0, hLχ⟩ := profile_lipschitz hχ
  have hω : |ω| ≤ 1 := by
    have h0 := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;> simp [h]
  set Kc : ℝ := (16 * Lχ + 27) * max 1 |C₀| with hKc
  have hCm0 : 0 < max 1 |C₀| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKc0 : 0 < Kc := by positivity
  refine ⟨4 * Kc, max N₁ 1, ?_⟩
  intro f φ hsol N hN Kε hK t ht z z'
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN1' : 1 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1'
  obtain ⟨hLm, hLip⟩ := hF f φ hsol N hN1 t ht
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  have hchar : IsVlasovCharacteristic cx.ω cx.f cx.φ := hsol.characteristic
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hεm : cutoffScale β N ≤ mLong β κ N := cutoffScale_le_mLong hD.beta_mem hD.kappa_mem hN1'
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set J1 : ℝ := cx.jPair 1 ε N m t z z' with hJ1
  have hJ10 : 0 ≤ J1 := by
    rw [hJ1]; unfold AvgCtx.jPair
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hm.le fun s _ => ?_)
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hJ : cx.jPair (4 * Kc) ε N m t z z' = 4 * Kc * J1 := by
    rw [hJ1]; unfold AvgCtx.jPair; ring
  have hcont : ∀ Q Q' : Phase, Continuous fun s : ℝ => cx.relPos t (-s) Q Q' := fun Q Q' =>
    shiftCtx_relPos_neg_continuous hchar χ _ t Q Q'
  have step : ∀ (Q Q' : Phase) (a : ℝ), a ≤ ε / 8 →
      (∀ s ∈ Set.Icc (0 : ℝ) m, ‖cx.relPos t (-s) Q Q' - cx.relPos t (-s) z z'‖ ≤ a) →
      ‖cx.dPair Kε N m t Q Q' - cx.dPair Kε N m t z z'‖ ≤ Kc / m * a * J1 :=
    fun Q Q' a ha hd => dPair_sub_le (c := cx) hχ hLχ0 hLχ hK hω hε hm hεm N t z z' Q Q'
      (hcont z z') (hcont Q Q') ha hd
  have hKm : Kc / m * m = Kc := by field_simp
  -- the four Lipschitz bounds
  have b1 : ‖fderiv ℝ (fun v : Pos => cx.dPair Kε N m t (z.1, v) z') z.2‖ ≤ 2 * Kc * J1 := by
    refine norm_fderiv_le_of_lip_near (r := ε / (16 * m)) (by positivity) (by positivity) ?_
    intro v hv
    have hv' : 2 * m * ‖v - z.2‖ ≤ ε / 8 := by
      calc 2 * m * ‖v - z.2‖ ≤ 2 * m * (ε / (16 * m)) := by gcongr
        _ = ε / 8 := by field_simp; ring
    have := step (z.1, v) z' (2 * m * ‖v - z.2‖) hv' (fun s hs => by
      have e : cx.relPos t (-s) (z.1, v) z' - cx.relPos t (-s) z z' =
          (cx.pathAt t (-s) (z.1, v)).1 - (cx.pathAt t (-s) (z.1, z.2)).1 := by
        simp only [AvgCtx.relPos]; abel
      rw [e]
      refine (flow_vel_lip hchar hLf0 hLm hLip hs z.1 v z.2).trans ?_
      gcongr; exact hs.2)
    calc _ ≤ Kc / m * (2 * m * ‖v - z.2‖) * J1 := this
      _ = 2 * Kc * J1 * ‖v - z.2‖ := by field_simp
  have b2 : m * ‖fderiv ℝ (fun x : Pos => cx.dPair Kε N m t (x, z.2) z') z.1‖ ≤ 2 * Kc * J1 := by
    have : ‖fderiv ℝ (fun x : Pos => cx.dPair Kε N m t (x, z.2) z') z.1‖ ≤ 2 * Kc / m * J1 := by
      refine norm_fderiv_le_of_lip_near (r := ε / 16) (by positivity) (by positivity) ?_
      intro x hx
      have hx' : 2 * ‖x - z.1‖ ≤ ε / 8 := by linarith
      have := step (x, z.2) z' (2 * ‖x - z.1‖) hx' (fun s hs => by
        have e : cx.relPos t (-s) (x, z.2) z' - cx.relPos t (-s) z z' =
            (cx.pathAt t (-s) (x, z.2)).1 - (cx.pathAt t (-s) (z.1, z.2)).1 := by
          simp only [AvgCtx.relPos]; abel
        rw [e]
        exact flow_pos_lip hchar hLf0 hm.le hLm hLip hs x z.1 z.2)
      calc _ ≤ Kc / m * (2 * ‖x - z.1‖) * J1 := this
        _ = 2 * Kc / m * J1 * ‖x - z.1‖ := by ring
    calc m * _ ≤ m * (2 * Kc / m * J1) := mul_le_mul_of_nonneg_left this hm.le
      _ = 2 * Kc * J1 := by field_simp
  have b3 : ‖fderiv ℝ (fun v : Pos => cx.dPair Kε N m t z (z'.1, v)) z'.2‖ ≤ 2 * Kc * J1 := by
    refine norm_fderiv_le_of_lip_near (r := ε / (16 * m)) (by positivity) (by positivity) ?_
    intro v hv
    have hv' : 2 * m * ‖v - z'.2‖ ≤ ε / 8 := by
      calc 2 * m * ‖v - z'.2‖ ≤ 2 * m * (ε / (16 * m)) := by gcongr
        _ = ε / 8 := by field_simp; ring
    have := step z (z'.1, v) (2 * m * ‖v - z'.2‖) hv' (fun s hs => by
      have e : cx.relPos t (-s) z (z'.1, v) - cx.relPos t (-s) z z' =
          -((cx.pathAt t (-s) (z'.1, v)).1 - (cx.pathAt t (-s) (z'.1, z'.2)).1) := by
        simp only [AvgCtx.relPos]; abel
      rw [e, norm_neg]
      refine (flow_vel_lip hchar hLf0 hLm hLip hs z'.1 v z'.2).trans ?_
      gcongr; exact hs.2)
    calc _ ≤ Kc / m * (2 * m * ‖v - z'.2‖) * J1 := this
      _ = 2 * Kc * J1 * ‖v - z'.2‖ := by field_simp
  have b4 : m * ‖fderiv ℝ (fun x : Pos => cx.dPair Kε N m t z (x, z'.2)) z'.1‖ ≤ 2 * Kc * J1 := by
    have : ‖fderiv ℝ (fun x : Pos => cx.dPair Kε N m t z (x, z'.2)) z'.1‖ ≤ 2 * Kc / m * J1 := by
      refine norm_fderiv_le_of_lip_near (r := ε / 16) (by positivity) (by positivity) ?_
      intro x hx
      have hx' : 2 * ‖x - z'.1‖ ≤ ε / 8 := by linarith
      have := step z (x, z'.2) (2 * ‖x - z'.1‖) hx' (fun s hs => by
        have e : cx.relPos t (-s) z (x, z'.2) - cx.relPos t (-s) z z' =
            -((cx.pathAt t (-s) (x, z'.2)).1 - (cx.pathAt t (-s) (z'.1, z'.2)).1) := by
          simp only [AvgCtx.relPos]; abel
        rw [e, norm_neg]
        exact flow_pos_lip hchar hLf0 hm.le hLm hLip hs x z'.1 z'.2)
      calc _ ≤ Kc / m * (2 * ‖x - z'.1‖) * J1 := this
        _ = 2 * Kc / m * J1 * ‖x - z'.1‖ := by ring
    calc m * _ ≤ m * (2 * Kc / m * J1) := mul_le_mul_of_nonneg_left this hm.le
      _ = 2 * Kc * J1 := by field_simp
  dsimp only
  rw [hJ]
  exact ⟨by linarith, by linarith⟩
/-- **Domination** (rev3 L956-958, R3.3.3; B.3.3): for a datum, `C₀` and `χ` there are a
constant `C` (the `C` of `B_{ik}, J_{ik}`) and `N₀` such that for `N ≥ N₀`, `t ∈ [0, T]`, every
solution, `K_ε` of the class `eq:core` and pair of phase points, with `m = mLong`,
`ε = cutoffScale`: `|d_{ik}| + m |A_{ik}| ≤ B_{ik}`, and the derivatives of `d_{ik}` in the
velocity and position of either point satisfy `|∇_v d| + m |∇_x d| ≤ J_{ik}` (operator norms). -/
theorem shift_domination :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∃ Cb : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      (let c := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       ‖c.dPair Kε N (mLong β κ N) t z z'‖ + mLong β κ N * ‖c.aPair Kε N (mLong β κ N) t z z'‖ ≤
          c.bPair Cb (cutoffScale β N) N (mLong β κ N) t z z' ∧
        (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t (z.1, v) z') z.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t (x, z.2) z') z.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z') ∧
        (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t z (z'.1, v)) z'.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t z (x, z'.2)) z'.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z')) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  obtain ⟨Cb₂, N₂, h₂⟩ := shift_domination_deriv ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  have hβ : 1 / 2 ≤ β := hD.beta_mem.1
  have hω : |ω| ≤ 1 := by
    have h0 := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;> simp [h]
  refine ⟨max (8 * max 1 |C₀|) Cb₂, max N₂ 1, ?_⟩
  intro f φ hsol N hN Kε hK t ht z z'
  have hN2 : N₂ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNpos _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNpos _) _
  obtain ⟨hd1, hd2⟩ := h₂ f φ hsol N hN2 Kε hK t ht z z'
  have hcont : Continuous fun s : ℝ =>
      (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t (-s) z z' := by
    have hpc : ∀ w : Phase, Continuous (fun s : ℝ => φ (t + s) t w) := fun w => by
      have : Continuous (fun r : ℝ => φ r t w) :=
        continuous_iff_continuousAt.2 fun r => (hsol.characteristic.deriv t w r).continuousAt
      exact this.comp (continuous_const.add continuous_id)
    exact (continuous_fst.comp ((hpc z).comp continuous_neg)).sub
      (continuous_fst.comp ((hpc z').comp continuous_neg))
  have hv := dPair_aPair_le (c := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) hχ hK hω hε
    hm N t z z' hcont
  refine ⟨hv.trans ?_, ?_, ?_⟩
  · exact AvgCtx.bPair_mono _ (le_max_left _ _) hε.le N hm.le t z z'
  · exact hd1.trans (AvgCtx.jPair_mono _ (le_max_right _ _) hε.le N hm.le t z z')
  · exact hd2.trans (AvgCtx.jPair_mono _ (le_max_right _ _) hε.le N hm.le t z z')

end CoulombCutoff
