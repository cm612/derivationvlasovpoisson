module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MltSVel

/-! # Job MKt, lemma D2: relative velocity over a short window, for slow pairs

For two marks `w₀ w₁`, with `Δx = (φ · w₀ - φ · w₁).1` and `Δv = (φ · w₀ - φ · w₁).2`, on a window `[a,b]` of
length at most `h` the field difference is `G = E(x₀) - E(x₁)` with `‖G‖ ≤ Cf ‖Δx‖`. If `Cf h² ≤ 1/4`, and
`‖Δx(t₀)‖ ≤ r`, `‖Δv(a)‖ ≤ u`, `r/h ≤ u`, then for `t, t₀ ∈ [a,b]`:
`‖Δv(t)‖ ≤ 2u` and `‖Δx(t)‖ ≤ r + 2hu`.

No lower bound on the size of `u` is needed: the bound is relative to `u`, so it holds for arbitrarily slow pairs.
The window scale `h` is only required to satisfy `Cf h² ≤ 1/4` (true for `h = scTau N` and large `N`, as in `mlt_small_tau`).
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set

/-- Abstract core: a Lipschitz-type ODE estimate on a window of length at most `h`. -/
theorem mkt_vel_core {X V G : ℝ → Pos} {Cf h a b : ℝ} (hCf : 0 ≤ Cf) (hh : 0 < h) (hab : a ≤ b)
    (hba : b - a ≤ h) (hsmall : Cf * h ^ 2 ≤ 1 / 4)
    (hX : ∀ v ∈ Icc a b, HasDerivWithinAt X (V v) (Icc a b) v)
    (hV : ∀ v ∈ Icc a b, HasDerivWithinAt V (G v) (Icc a b) v)
    (hG : ∀ v ∈ Icc a b, ‖G v‖ ≤ Cf * ‖X v‖)
    {t₀ t r u : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hr : ‖X t₀‖ ≤ r) (hu : ‖V a‖ ≤ u) (hru : r / h ≤ u) :
    ‖V t‖ ≤ 2 * u ∧ ‖X t‖ ≤ r + 2 * h * u := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hVc : ContinuousOn (fun v => ‖V v‖) (Icc a b) := fun v hv => (hV v hv).continuousWithinAt.norm
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, haI⟩ hVc
  have hVM : ∀ v ∈ Icc a b, ‖V v‖ ≤ ‖V m‖ := fun v hv => isMaxOn_iff.1 hmax v hv
  have hM0 : 0 ≤ ‖V m‖ := norm_nonneg _
  have hu0 : 0 ≤ u := le_trans (norm_nonneg _) hu
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hr
  have hru' : r ≤ u * h := (div_le_iff₀ hh).1 hru
  -- the triangle inequality in the form used below
  have tri : ∀ p q : Pos, ‖p‖ ≤ ‖q‖ + ‖p - q‖ := fun p q => by
    calc ‖p‖ = ‖q + (p - q)‖ := by congr 1; abel
      _ ≤ ‖q‖ + ‖p - q‖ := norm_add_le _ _
  -- the position stays within `r + M h` on the window
  have hXm : ∀ x ∈ Icc a b, ‖X x‖ ≤ r + ‖V m‖ * h := by
    intro x hx
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := X) (f' := V) (s := Icc a b)
      (C := ‖V m‖) (fun v hv => hX v hv) hVM (convex_Icc _ _) ht₀ hx
    have h2 : ‖x - t₀‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2, ht₀.1, ht₀.2]
    have h3 := mul_le_mul_of_nonneg_left h2 hM0
    have h4 := tri (X x) (X t₀)
    linarith
  -- the field along the window is bounded by `Cf (r + M h)`
  have hGb : ∀ x ∈ Icc a b, ‖G x‖ ≤ Cf * (r + ‖V m‖ * h) := fun x hx =>
    (hG x hx).trans (mul_le_mul_of_nonneg_left (hXm x hx) hCf)
  -- the velocity moves by at most `Cf (r + M h) h` on the window
  have hVd : ∀ t ∈ Icc a b, ‖V t - V a‖ ≤ Cf * (r + ‖V m‖ * h) * h := fun t ht' => by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := V) (f' := G) (s := Icc a b)
      (C := Cf * (r + ‖V m‖ * h)) (fun v hv => hV v hv) hGb (convex_Icc _ _) haI ht'
    have h2 : ‖t - a‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht'.1, ht'.2, haI.1, haI.2]
    have hK : 0 ≤ Cf * (r + ‖V m‖ * h) := mul_nonneg hCf (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    linarith
  -- hence `M ≤ u + Cf (r + M h) h`
  have hMle : ‖V m‖ ≤ u + Cf * (r + ‖V m‖ * h) * h := by
    have h4 := tri (V m) (V a)
    linarith [hVd m hm]
  -- absorb the `M` term: `Cf h r ≤ u/4` and `Cf h² M ≤ M/4`
  have e1 : Cf * (r + ‖V m‖ * h) * h = Cf * r * h + (Cf * h ^ 2) * ‖V m‖ := by ring
  have e2 : Cf * r * h ≤ Cf * (u * h) * h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hru' hCf) hh.le
  have e3 : Cf * (u * h) * h = (Cf * h ^ 2) * u := by ring
  have e4 : (Cf * h ^ 2) * u ≤ (1 / 4) * u := mul_le_mul_of_nonneg_right hsmall hu0
  have e5 : (Cf * h ^ 2) * ‖V m‖ ≤ (1 / 4) * ‖V m‖ := mul_le_mul_of_nonneg_right hsmall hM0
  have hM2 : ‖V m‖ ≤ 2 * u := by linarith
  have hVt : ‖V t‖ ≤ 2 * u := (hVM t ht).trans hM2
  refine ⟨hVt, ?_⟩
  have h5 := hXm t ht
  have h6 : ‖V m‖ * h ≤ 2 * u * h := mul_le_mul_of_nonneg_right hM2 hh.le
  linarith

/-- **D2**: the relative velocity over a window of length at most `h` (with `Cf h² ≤ 1/4`) is at most twice
its launch bound, and the relative position moves by at most `2hu`. -/
theorem mkt_near_vel (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf h : ℝ) (hh : 0 < h)
    (hsmall : Cf * h ^ 2 ≤ 1 / 4) :
    ∀ (F : Pred) (s : ℝ) (N : ℕ), F.Setup s P Bs T pad Cf cf N → ∀ (w₀ w₁ : Phase) (a b t₀ t : ℝ),
      a ∈ Icc F.α F.θ → b ∈ Icc F.α F.θ → a ≤ b → b - a ≤ h → t₀ ∈ Icc a b → t ∈ Icc a b →
      ∀ r u : ℝ, ‖(F.E.φ t₀ s w₀).1 - (F.E.φ t₀ s w₁).1‖ ≤ r →
        ‖(F.E.φ a s w₀).2 - (F.E.φ a s w₁).2‖ ≤ u → r / h ≤ u →
        ‖(F.E.φ t s w₀).2 - (F.E.φ t s w₁).2‖ ≤ 2 * u ∧
          ‖(F.E.φ t s w₀).1 - (F.E.φ t s w₁).1‖ ≤ r + 2 * h * u := by
  intro F s N hS w₀ w₁ a b t₀ t ha hb hab hba ht₀ ht r u hr hu hru
  have hCf : 0 ≤ Cf := hS.env.data.C_pos.le
  have hp := hS.env.data.pad_pos
  have hwin : ∀ v ∈ Icc F.α F.θ, v ∈ paddedWindow F.E.T pad := fun v hv =>
    ⟨by linarith [hS.ok.start, hv.1], by linarith [hS.ok.stop, hv.2]⟩
  have hI : ∀ v ∈ Icc a b, v ∈ Icc F.α F.θ := fun v hv => ⟨by linarith [ha.1, hv.1], by linarith [hb.2, hv.2]⟩
  have hd : ∀ (w : Phase) (v : ℝ), v ∈ Icc F.α F.θ →
      HasDerivAt (fun u => F.E.φ u s w) ((F.E.φ v s w).2, RepulsiveChaos.E F.E.f v (F.E.φ v s w).1) v :=
    fun w v hv => hS.env.flow.deriv s (hwin s hS.mem) v (hwin v hv) w
  have hx : ∀ (w : Phase) (v : ℝ), v ∈ Icc F.α F.θ →
      HasDerivAt (fun u => (F.E.φ u s w).1) (F.E.φ v s w).2 v := fun w v hv =>
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hd w v hv)
  have hy : ∀ (w : Phase) (v : ℝ), v ∈ Icc F.α F.θ →
      HasDerivAt (fun u => (F.E.φ u s w).2) (RepulsiveChaos.E F.E.f v (F.E.φ v s w).1) v := fun w v hv =>
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hd w v hv)
  have hL : ∀ v ∈ Icc F.α F.θ, ∀ p q : Pos,
      ‖RepulsiveChaos.E F.E.f v p - RepulsiveChaos.E F.E.f v q‖ ≤ Cf * ‖p - q‖ := fun v hv p q =>
    dns_repulsive_field_lipschitz hS.env.data (hwin v hv) p q
  exact mkt_vel_core (X := fun v => (F.E.φ v s w₀).1 - (F.E.φ v s w₁).1)
    (V := fun v => (F.E.φ v s w₀).2 - (F.E.φ v s w₁).2)
    (G := fun v => RepulsiveChaos.E F.E.f v (F.E.φ v s w₀).1 - RepulsiveChaos.E F.E.f v (F.E.φ v s w₁).1)
    hCf hh hab hba hsmall
    (fun v hv => ((hx w₀ v (hI v hv)).sub (hx w₁ v (hI v hv))).hasDerivWithinAt)
    (fun v hv => ((hy w₀ v (hI v hv)).sub (hy w₁ v (hI v hv))).hasDerivWithinAt)
    (fun v hv => hL v (hI v hv) _ _) ht₀ ht hr hu hru

end ChaosF.Proofs
