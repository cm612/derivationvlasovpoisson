module

public import ChaosF.Section3.SamplingDefs
public import ChaosF.Section3.Proofs.MeetProb

/-! # Part F, Section 3: one-visit bound (proof of `visit_probability`, first part)

Basic estimates: smallness of `N^eH`, the bounded velocity integral of the density, volumes of balls,
the preimage bound for maps close to the identity, and the one-visit bound.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

open ChaosF S3

/-- `N^eH` is small for large `N`. -/
lemma vp_sc_small (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → sc eH N ≤ ε := by
  have hneg : 0 < -eH := by norm_num [eH, eta]
  obtain ⟨N₁, hN₁⟩ := sp_absorb (1 / ε) (-eH) hneg
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN1)
  have h := hN₁ N hNN
  have e : sc eH N = ((N : ℝ) ^ (-eH))⁻¹ := by
    unfold sc
    rw [Real.rpow_neg hN0.le, inv_inv]
  rw [e]
  have hpos : 0 < (1 / ε) := by positivity
  have := inv_anti₀ hpos h
  rw [one_div, inv_inv] at this
  exact this

/-- The field `E f t` is bounded by `Cf` on the padded window. -/
lemma vp_E_bound (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (t : ℝ) (ht : t ∈ paddedWindow T pad) (x : Pos) : ‖RepulsiveChaos.E f t x‖ ≤ Cf := by
  have h := hf.field_score_derivatives t ht (x, 0) 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  have := norm_nonneg (score f t (x, 0))
  exact le_trans (by linarith) h

/-- `(1+t)^4 e^{-ct}` is bounded for `t ≥ 0`. -/
lemma vp_poly_exp (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ 4 * Real.exp (-c * t) ≤ 8 * (c ^ 4 + 24) / c ^ 4 := by
  have hE : 0 < Real.exp (c * t) := Real.exp_pos _
  have h1 : (1 + t) ^ 4 ≤ 8 * (1 + t ^ 4) := by
    nlinarith [sq_nonneg (t - 1), sq_nonneg (t ^ 2 - 1), mul_nonneg ht ht, pow_nonneg ht 3,
      pow_nonneg ht 4]
  have h2 : (c * t) ^ 4 / 24 ≤ Real.exp (c * t) := by
    have := Real.pow_div_factorial_le_exp (x := c * t) (by positivity) 4
    norm_num [Nat.factorial] at this
    exact this
  have h3 : 1 ≤ Real.exp (c * t) := Real.one_le_exp (by positivity)
  have hc4 : 0 < c ^ 4 := by positivity
  have h4 : t ^ 4 * c ^ 4 ≤ 24 * Real.exp (c * t) := by
    have : (c * t) ^ 4 = t ^ 4 * c ^ 4 := by ring
    linarith
  have h5 : (1 + t) ^ 4 * c ^ 4 ≤ 8 * (c ^ 4 + 24) * Real.exp (c * t) := by
    have hc0 : 0 ≤ c ^ 4 := hc4.le
    nlinarith [mul_le_mul_of_nonneg_right h1 hc0]
  have hinv : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [le_div_iff₀ hc4]
  have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-c * t)).le
  calc (1 + t) ^ 4 * Real.exp (-c * t) * c ^ 4
      = ((1 + t) ^ 4 * c ^ 4) * Real.exp (-c * t) := by ring
    _ ≤ (8 * (c ^ 4 + 24) * Real.exp (c * t)) * Real.exp (-c * t) := h6
    _ = 8 * (c ^ 4 + 24) := by linear_combination 8 * (c ^ 4 + 24) * hinv

/-- The velocity weight `exp(-c|v|)` is integrable on the velocity space. -/
lemma vp_vel_integrable (c : ℝ) (hc : 0 < c) : Integrable (fun v : Pos => Real.exp (-c * ‖v‖)) := by
  have hg : Integrable (fun v : Pos => (8 * (c ^ 4 + 24) / c ^ 4) * (1 + ‖v‖) ^ (-(4 : ℝ))) := by
    apply Integrable.const_mul
    exact integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact (by fun_prop : Continuous fun v : Pos => Real.exp (-c * ‖v‖)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hp : (1 + ‖v‖) ^ (-(4 : ℝ)) = ((1 + ‖v‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [hp]
    have key := vp_poly_exp c hc ‖v‖ (norm_nonneg _)
    have hpos : 0 < (1 + ‖v‖) ^ 4 := by positivity
    calc Real.exp (-c * ‖v‖)
        = (1 + ‖v‖) ^ 4 * Real.exp (-c * ‖v‖) * ((1 + ‖v‖) ^ 4)⁻¹ := by
          field_simp
      _ ≤ 8 * (c ^ 4 + 24) / c ^ 4 * ((1 + ‖v‖) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right key (by positivity)

/-- The velocity integral of `exp(-c|v|)` is finite. -/
lemma vp_vel_lint (c : ℝ) (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖)) ≤ ENNReal.ofReal M := by
  refine ⟨(∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖))).toReal, ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal (vp_vel_integrable c hc).lintegral_lt_top.ne]

/-- Volume of a closed ball in the position space. -/
lemma vp_vol_ball (c : Pos) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (Metric.closedBall c ρ) = ENNReal.ofReal (sp_C0 * ρ ^ 3) := by
  rw [Measure.addHaar_closedBall _ c hρ, finrank_euclideanSpace_fin, sp_ball_ofReal,
    ← ENNReal.ofReal_mul (pow_nonneg hρ 3)]
  congr 1
  ring

/-- A map which is close to the identity has a preimage of a ball of small volume. -/
lemma vp_preimage_vol (g : Pos → Pos) (hg : ∀ x y : Pos, ‖(g x - g y) - (x - y)‖ ≤ ‖x - y‖ / 2)
    (c : Pos) (r : ℝ) (hr : 0 ≤ r) :
    volume {x : Pos | ‖g x - c‖ ≤ r} ≤ ENNReal.ofReal (sp_C0 * (4 * r) ^ 3) := by
  rcases Set.eq_empty_or_nonempty {x : Pos | ‖g x - c‖ ≤ r} with hE | ⟨x0, hx0⟩
  · rw [hE, measure_empty]; exact zero_le
  · rw [← vp_vol_ball x0 (4 * r) (by linarith)]
    apply measure_mono
    intro x hx
    have hxS : ‖g x - c‖ ≤ r := hx
    have hx0S : ‖g x0 - c‖ ≤ r := hx0
    have e1 := hg x x0
    have e2 : ‖g x - g x0‖ ≤ 2 * r := by
      calc ‖g x - g x0‖ = ‖(g x - c) - (g x0 - c)‖ := by congr 1; abel
        _ ≤ ‖g x - c‖ + ‖g x0 - c‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    have e4 : ‖x - x0‖ ≤ ‖g x - g x0‖ + ‖(g x - g x0) - (x - x0)‖ := by
      have := norm_sub_le (g x - g x0) ((g x - g x0) - (x - x0))
      rwa [sub_sub_cancel] at this
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith

/-- Marginal bound: the mass of `A × univ` under a density bounded by `Cf exp(-c|v|)`. -/
lemma vp_marg (Cf c M : ℝ) (hCf : 0 ≤ Cf) (g : Phase → ℝ)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ Cf * Real.exp (-c * ‖z.2‖)) (A : Set Pos) (hA : MeasurableSet A)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖)) ≤ ENNReal.ofReal M) :
    CoulombCutoff.initialMeasure g (A ×ˢ univ) ≤ ENNReal.ofReal (Cf * M) * volume A := by
  have hS : MeasurableSet (A ×ˢ (univ : Set Pos)) := hA.prod MeasurableSet.univ
  unfold CoulombCutoff.initialMeasure
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, Measure.volume_eq_prod]
  have hpt : ∀ z : Phase, (A ×ˢ (univ : Set Pos)).indicator (fun z => ENNReal.ofReal (g z)) z ≤
      (A.indicator (fun _ => (1 : ℝ≥0∞)) z.1) *
        (ENNReal.ofReal Cf * ENNReal.ofReal (Real.exp (-c * ‖z.2‖))) := by
    intro z
    by_cases hz : z.1 ∈ A
    · rw [Set.indicator_of_mem (show z ∈ A ×ˢ univ from ⟨hz, trivial⟩),
        Set.indicator_of_mem hz, one_mul, ← ENNReal.ofReal_mul hCf]
      exact ENNReal.ofReal_le_ofReal ((hg z).2.trans (le_of_eq rfl))
    · rw [Set.indicator_of_notMem (show z ∉ A ×ˢ univ from fun h => hz h.1),
        Set.indicator_of_notMem hz, zero_mul]
  have hG : ENNReal.ofReal Cf * ∫⁻ y : Pos, ENNReal.ofReal (Real.exp (-c * ‖y‖)) ≤
      ENNReal.ofReal (Cf * M) := by
    rw [ENNReal.ofReal_mul hCf]
    gcongr
  calc ∫⁻ z, (A ×ˢ (univ : Set Pos)).indicator (fun z => ENNReal.ofReal (g z)) z
        ∂((volume : Measure Pos).prod volume)
      ≤ ∫⁻ z, (A.indicator (fun _ => (1 : ℝ≥0∞)) z.1) *
          (ENNReal.ofReal Cf * ENNReal.ofReal (Real.exp (-c * ‖z.2‖)))
          ∂((volume : Measure Pos).prod volume) := lintegral_mono hpt
    _ = (∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x) *
          ∫⁻ y, ENNReal.ofReal Cf * ENNReal.ofReal (Real.exp (-c * ‖y‖)) := by
        exact lintegral_prod_mul (f := fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) x)
          (g := fun y => ENNReal.ofReal Cf * ENNReal.ofReal (Real.exp (-c * ‖y‖)))
          (measurable_const.indicator hA).aemeasurable
          (by fun_prop : Measurable fun y : Pos =>
            ENNReal.ofReal Cf * ENNReal.ofReal (Real.exp (-c * ‖y‖))).aemeasurable
    _ = volume A * (ENNReal.ofReal Cf * ∫⁻ y : Pos, ENNReal.ofReal (Real.exp (-c * ‖y‖))) := by
        rw [lintegral_indicator_const hA, one_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ volume A * ENNReal.ofReal (Cf * M) := by gcongr
    _ = ENNReal.ofReal (Cf * M) * volume A := mul_comm _ _

/-- The reference flow pushes the one-mark law: the mass of `ref s ⁻¹' S` is the law at time `t₀ + s`. -/
lemma vp_ref_mass (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (s : ℝ) (hs : t₀ + s ∈ Icc (-pad / 2) (T + pad / 2))
    (S : Set Phase) (hS : MeasurableSet S) :
    markLaw f t₀ ((fun z => ref φ t₀ s z) ⁻¹' S) = CoulombCutoff.initialMeasure (f (t₀ + s)) S := by
  have ht0' : t₀ ∈ Ioo (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain ⟨_, hmap⟩ := sp_flow_push T pad Cf cf f hf φ hφ hpad hT (t₀ + s) hs t₀ ht0'
  have hwin : t₀ + s ∈ paddedWindow T pad := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hwin0 : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hmeas : Measurable (φ (t₀ + s) t₀) :=
    (sp_cont T pad f φ hφ (t₀ + s) t₀ hwin hwin0).measurable
  unfold markLaw
  rw [← hmap, Measure.map_apply hmeas hS]
  rfl

/-- Lipschitz property of the position map at time `l` of the flow started at `(x, v)` at time `e`. -/
lemma vp_bl_pos (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (e l : ℝ)
    (he : e ∈ paddedWindow T pad) (hel : e ≤ l)
    (hW : ∀ w ∈ Icc e l, w ∈ paddedWindow T pad)
    (hsm : max 1 Cf * (l - e) ≤ 1 / 21) (x y v : Pos) :
    ‖((φ l e (x, v)).1 - (φ l e (y, v)).1) - (x - y)‖ ≤ ‖x - y‖ / 2 := by
  set K' := max 1 Cf with hK'
  have hK1 : 1 ≤ K' := le_max_left _ _
  have hδ : 0 ≤ l - e := by linarith
  have hW' : ∀ w ∈ Icc e (e + (l - e)), w ∈ paddedWindow T pad := fun w hw =>
    hW w ⟨hw.1, by linarith [hw.2]⟩
  have hsub : ∀ w ∈ Icc e (e + (l - e)), ∀ a b : Pos, ‖E f w a - E f w b‖ ≤ Cf * ‖a - b‖ :=
    fun w hw a b => sp_E_lip T pad Cf cf f hf w (hW' w hw) a b
  have ha : ∀ w ∈ Icc e (e + (l - e)), HasDerivAt (fun τ => φ τ e (x, v))
      ((φ w e (x, v)).2, RepulsiveChaos.E f w (φ w e (x, v)).1) w :=
    fun w hw => hφ.deriv e he w (hW' w hw) (x, v)
  have hb : ∀ w ∈ Icc e (e + (l - e)), HasDerivAt (fun τ => φ τ e (y, v))
      ((φ w e (y, v)).2, RepulsiveChaos.E f w (φ w e (y, v)).1) w :=
    fun w hw => hφ.deriv e he w (hW' w hw) (y, v)
  have h0 : ‖(fun τ => φ τ e (x, v)) e - (fun τ => φ τ e (y, v)) e‖ ≤ ‖x - y‖ := by
    simp only [hφ.self e he]
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    simp
  have key := sp_drift Cf (l - e) ‖x - y‖ e (fun τ => φ τ e (x, v)) (fun τ => φ τ e (y, v))
    (fun w => RepulsiveChaos.E f w) hδ ha hb hsub h0 l (by constructor <;> linarith)
  have hexp : Real.exp (K' * (l - e)) ≤ 21 / 20 :=
    sp_exp_small _ (mul_nonneg (by linarith) hδ) hsm
  have hδ21 : l - e ≤ 1 / 21 := by nlinarith
  have h2 : Real.exp (K' * (l - e)) * (l - e) ≤ 1 / 20 := by
    have := mul_le_mul_of_nonneg_right hexp hδ
    linarith
  have hn := norm_nonneg (x - y)
  have hprod : ‖x - y‖ * Real.exp (K' * (l - e)) * (l - e) ≤ ‖x - y‖ / 2 := by
    calc ‖x - y‖ * Real.exp (K' * (l - e)) * (l - e)
        = ‖x - y‖ * (Real.exp (K' * (l - e)) * (l - e)) := by ring
      _ ≤ ‖x - y‖ * (1 / 20) := mul_le_mul_of_nonneg_left h2 hn
      _ ≤ ‖x - y‖ / 2 := by linarith
  have e1 : (φ e e (x, v)).1 - (φ e e (y, v)).1 = x - y := by
    rw [hφ.self e he, hφ.self e he]
  have key1 := key.1
  beta_reduce at key1
  rw [e1] at key1
  exact key1.trans hprod

/-- Lipschitz property of the velocity map at time `l` of the flow started at `(x, v)` at time `e`. -/
lemma vp_bl_vel (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (e l : ℝ)
    (he : e ∈ paddedWindow T pad) (hel : e ≤ l)
    (hW : ∀ w ∈ Icc e l, w ∈ paddedWindow T pad)
    (hsm : max 1 Cf * (l - e) ≤ 1 / 21) (x v w : Pos) :
    ‖((φ l e (x, v)).2 - (φ l e (x, w)).2) - (v - w)‖ ≤ ‖v - w‖ / 2 := by
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hδ : 0 ≤ l - e := by linarith
  have hW' : ∀ r ∈ Icc e (e + (l - e)), r ∈ paddedWindow T pad := fun r hr =>
    hW r ⟨hr.1, by linarith [hr.2]⟩
  have hsub : ∀ r ∈ Icc e (e + (l - e)), ∀ a b : Pos, ‖E f r a - E f r b‖ ≤ Cf * ‖a - b‖ :=
    fun r hr a b => sp_E_lip T pad Cf cf f hf r (hW' r hr) a b
  have ha : ∀ r ∈ Icc e (e + (l - e)), HasDerivAt (fun τ => φ τ e (x, v))
      ((φ r e (x, v)).2, RepulsiveChaos.E f r (φ r e (x, v)).1) r :=
    fun r hr => hφ.deriv e he r (hW' r hr) (x, v)
  have hb : ∀ r ∈ Icc e (e + (l - e)), HasDerivAt (fun τ => φ τ e (x, w))
      ((φ r e (x, w)).2, RepulsiveChaos.E f r (φ r e (x, w)).1) r :=
    fun r hr => hφ.deriv e he r (hW' r hr) (x, w)
  have h0 : ‖(fun τ => φ τ e (x, v)) e - (fun τ => φ τ e (x, w)) e‖ ≤ ‖v - w‖ := by
    simp only [hφ.self e he]
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    simp
  have key := sp_drift Cf (l - e) ‖v - w‖ e (fun τ => φ τ e (x, v)) (fun τ => φ τ e (x, w))
    (fun r => RepulsiveChaos.E f r) hδ ha hb hsub h0 l (by constructor <;> linarith)
  have hexp : Real.exp (max 1 Cf * (l - e)) ≤ 21 / 20 :=
    sp_exp_small _ (mul_nonneg (by linarith) hδ) hsm
  have h2 : Real.exp (max 1 Cf * (l - e)) * (max 1 Cf * (l - e)) ≤ 1 / 20 := by
    have := mul_le_mul hexp hsm (mul_nonneg (by linarith) hδ) (by norm_num : (0:ℝ) ≤ 21 / 20)
    linarith
  have hn := norm_nonneg (v - w)
  have hprod : max 1 Cf * (‖v - w‖ * Real.exp (max 1 Cf * (l - e))) * (l - e) ≤ ‖v - w‖ / 2 := by
    calc max 1 Cf * (‖v - w‖ * Real.exp (max 1 Cf * (l - e))) * (l - e)
        = ‖v - w‖ * (Real.exp (max 1 Cf * (l - e)) * (max 1 Cf * (l - e))) := by ring
      _ ≤ ‖v - w‖ * (1 / 20) := mul_le_mul_of_nonneg_left h2 hn
      _ ≤ ‖v - w‖ / 2 := by linarith
  have e1 : (φ e e (x, v)).2 - (φ e e (x, w)).2 = v - w := by
    rw [hφ.self e he, hφ.self e he]
  have key1 := key.2
  beta_reduce at key1
  rw [e1] at key1
  exact key1.trans hprod

/-- Norm splitting: `‖X‖ ≤ ‖Y‖ + ‖X - Y‖`. -/
lemma vp_norm_split {E : Type*} [NormedAddCommGroup E] (X Y : E) : ‖X‖ ≤ ‖Y‖ + ‖X - Y‖ := by
  have h := norm_add_le Y (X - Y)
  have e : Y + (X - Y) = X := by abel
  rw [e] at h
  exact h

/-- Fibre bound, velocity at the earlier time `e`, position at the later time `l`. -/
lemma vp_fiber_vp (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (e l : ℝ)
    (he : e ∈ paddedWindow T pad) (hl : l ∈ paddedWindow T pad) (hel : e ≤ l)
    (hW : ∀ w ∈ Icc e l, w ∈ paddedWindow T pad)
    (hsm : max 1 Cf * (l - e) ≤ 1 / 21) (ce cl : Pos) (ρ1 ρ2 : ℝ) (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2) :
    volume {w : Phase | ‖w.2 - ce‖ ≤ ρ1 ∧ ‖(φ l e w).1 - cl‖ ≤ ρ2} ≤
      ENNReal.ofReal (sp_C0 * ρ1 ^ 3) * ENNReal.ofReal (sp_C0 * (4 * ρ2) ^ 3) := by
  have hmeas : Measurable (φ l e) := (sp_cont T pad f φ hφ l e hl he).measurable
  have hm1 : Measurable (fun w : Phase => ‖w.2 - ce‖) := (measurable_snd.sub_const ce).norm
  have hm2 : Measurable (fun w : Phase => ‖(φ l e w).1 - cl‖) :=
    ((measurable_fst.comp hmeas).sub_const cl).norm
  have hS : MeasurableSet {w : Phase | ‖w.2 - ce‖ ≤ ρ1 ∧ ‖(φ l e w).1 - cl‖ ≤ ρ2} :=
    (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS]
  calc ∫⁻ v, volume ((fun x : Pos => (x, v)) ⁻¹'
          {w : Phase | ‖w.2 - ce‖ ≤ ρ1 ∧ ‖(φ l e w).1 - cl‖ ≤ ρ2})
      ≤ ∫⁻ v, (Metric.closedBall ce ρ1).indicator
          (fun _ => ENNReal.ofReal (sp_C0 * (4 * ρ2) ^ 3)) v := by
        apply lintegral_mono
        intro v
        dsimp only
        by_cases hv : v ∈ Metric.closedBall ce ρ1
        · rw [Set.indicator_of_mem hv]
          calc volume ((fun x : Pos => (x, v)) ⁻¹'
                  {w : Phase | ‖w.2 - ce‖ ≤ ρ1 ∧ ‖(φ l e w).1 - cl‖ ≤ ρ2})
              ≤ volume {x : Pos | ‖(φ l e (x, v)).1 - cl‖ ≤ ρ2} :=
                measure_mono (fun x hx => hx.2)
            _ ≤ ENNReal.ofReal (sp_C0 * (4 * ρ2) ^ 3) :=
                vp_preimage_vol (fun x => (φ l e (x, v)).1)
                  (fun x y => vp_bl_pos T pad Cf cf f hf φ hφ e l he hel hW hsm x y v) cl ρ2 hρ2
        · rw [Set.indicator_of_notMem hv]
          have hE : (fun x : Pos => (x, v)) ⁻¹'
              {w : Phase | ‖w.2 - ce‖ ≤ ρ1 ∧ ‖(φ l e w).1 - cl‖ ≤ ρ2} = ∅ := by
            ext x
            simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
            intro h
            exact absurd (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact h)) hv
          rw [hE, measure_empty]
    _ = ENNReal.ofReal (sp_C0 * (4 * ρ2) ^ 3) * volume (Metric.closedBall ce ρ1) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ = ENNReal.ofReal (sp_C0 * ρ1 ^ 3) * ENNReal.ofReal (sp_C0 * (4 * ρ2) ^ 3) := by
        rw [vp_vol_ball ce ρ1 hρ1, mul_comm]

/-- Fibre bound, position at the earlier time `e`, velocity at the later time `l`. -/
lemma vp_fiber_pv (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (e l : ℝ)
    (he : e ∈ paddedWindow T pad) (hl : l ∈ paddedWindow T pad) (hel : e ≤ l)
    (hW : ∀ w ∈ Icc e l, w ∈ paddedWindow T pad)
    (hsm : max 1 Cf * (l - e) ≤ 1 / 21) (ce cl : Pos) (ρ1 ρ2 : ℝ) (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2) :
    volume {w : Phase | ‖w.1 - cl‖ ≤ ρ2 ∧ ‖(φ l e w).2 - ce‖ ≤ ρ1} ≤
      ENNReal.ofReal (sp_C0 * ρ2 ^ 3) * ENNReal.ofReal (sp_C0 * (4 * ρ1) ^ 3) := by
  have hmeas : Measurable (φ l e) := (sp_cont T pad f φ hφ l e hl he).measurable
  have hm1 : Measurable (fun w : Phase => ‖w.1 - cl‖) := (measurable_fst.sub_const cl).norm
  have hm2 : Measurable (fun w : Phase => ‖(φ l e w).2 - ce‖) :=
    ((measurable_snd.comp hmeas).sub_const ce).norm
  have hS : MeasurableSet {w : Phase | ‖w.1 - cl‖ ≤ ρ2 ∧ ‖(φ l e w).2 - ce‖ ≤ ρ1} :=
    (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹'
          {w : Phase | ‖w.1 - cl‖ ≤ ρ2 ∧ ‖(φ l e w).2 - ce‖ ≤ ρ1})
      ≤ ∫⁻ x, (Metric.closedBall cl ρ2).indicator
          (fun _ => ENNReal.ofReal (sp_C0 * (4 * ρ1) ^ 3)) x := by
        apply lintegral_mono
        intro x
        dsimp only
        by_cases hx : x ∈ Metric.closedBall cl ρ2
        · rw [Set.indicator_of_mem hx]
          calc volume (Prod.mk x ⁻¹'
                  {w : Phase | ‖w.1 - cl‖ ≤ ρ2 ∧ ‖(φ l e w).2 - ce‖ ≤ ρ1})
              ≤ volume {v : Pos | ‖(φ l e (x, v)).2 - ce‖ ≤ ρ1} :=
                measure_mono (fun v hv => hv.2)
            _ ≤ ENNReal.ofReal (sp_C0 * (4 * ρ1) ^ 3) :=
                vp_preimage_vol (fun v => (φ l e (x, v)).2)
                  (fun v w => vp_bl_vel T pad Cf cf f hf φ hφ e l he hel hW hsm x v w) ce ρ1 hρ1
        · rw [Set.indicator_of_notMem hx]
          have hE : Prod.mk x ⁻¹'
              {w : Phase | ‖w.1 - cl‖ ≤ ρ2 ∧ ‖(φ l e w).2 - ce‖ ≤ ρ1} = ∅ := by
            ext v
            simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
            intro h
            exact absurd (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact h)) hx
          rw [hE, measure_empty]
    _ = ENNReal.ofReal (sp_C0 * (4 * ρ1) ^ 3) * volume (Metric.closedBall cl ρ2) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ = ENNReal.ofReal (sp_C0 * ρ2 ^ 3) * ENNReal.ofReal (sp_C0 * (4 * ρ1) ^ 3) := by
        rw [vp_vol_ball cl ρ2 hρ2, mul_comm]

/-- Comparison of two characteristics from the time `u` to `s`. -/
lemma vp_compare_char (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ)
    (ht₀ : t₀ ∈ paddedWindow T pad) (z z' : Phase) (u s P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hus : u ≤ s) (hsm : max 1 Cf * (s - u) ≤ 1 / 21)
    (hW : ∀ w ∈ Icc u s, t₀ + w ∈ paddedWindow T pad)
    (h1 : ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ P)
    (h2 : ‖(ref φ t₀ u z).2 - (ref φ t₀ u z').2‖ ≤ Q) :
    ‖(ref φ t₀ s z).1 - (ref φ t₀ s z').1‖ ≤ P + max P Q * (21 / 20) * (s - u) ∧
      ‖(ref φ t₀ s z).2 - (ref φ t₀ s z').2‖ ≤ Q + max 1 Cf * (max P Q * (21 / 20)) * (s - u) := by
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hK0 : 0 ≤ max 1 Cf := le_trans zero_le_one hK1
  have hδ : 0 ≤ s - u := by linarith
  have hM : 0 ≤ max P Q := le_max_of_le_left hP
  have hW' : ∀ r ∈ Icc u (u + (s - u)), t₀ + r ∈ paddedWindow T pad := fun r hr =>
    hW r ⟨hr.1, by linarith [hr.2]⟩
  have hsub : ∀ r ∈ Icc u (u + (s - u)), ∀ a b : Pos,
      ‖RepulsiveChaos.E f (t₀ + r) a - RepulsiveChaos.E f (t₀ + r) b‖ ≤ Cf * ‖a - b‖ :=
    fun r hr a b => sp_E_lip T pad Cf cf f hf (t₀ + r) (hW' r hr) a b
  have ha : ∀ r ∈ Icc u (u + (s - u)), HasDerivAt (fun w => ref φ t₀ w z)
      ((ref φ t₀ r z).2, RepulsiveChaos.E f (t₀ + r) (ref φ t₀ r z).1) r :=
    fun r hr => sp_ref_deriv T pad f φ hφ t₀ r ht₀ (hW' r hr) z
  have hb : ∀ r ∈ Icc u (u + (s - u)), HasDerivAt (fun w => ref φ t₀ w z')
      ((ref φ t₀ r z').2, RepulsiveChaos.E f (t₀ + r) (ref φ t₀ r z').1) r :=
    fun r hr => sp_ref_deriv T pad f φ hφ t₀ r ht₀ (hW' r hr) z'
  have h0 : ‖(fun w => ref φ t₀ w z) u - (fun w => ref φ t₀ w z') u‖ ≤ max P Q := by
    beta_reduce
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact max_le (h1.trans (le_max_left P Q)) (h2.trans (le_max_right P Q))
  have key := sp_drift Cf (s - u) (max P Q) u (fun w => ref φ t₀ w z) (fun w => ref φ t₀ w z')
    (fun w => RepulsiveChaos.E f (t₀ + w)) hδ ha hb hsub h0 s ⟨hus, by linarith⟩
  beta_reduce at key
  have hexp : Real.exp (max 1 Cf * (s - u)) ≤ 21 / 20 :=
    sp_exp_small _ (mul_nonneg hK0 hδ) hsm
  have hMe : max P Q * Real.exp (max 1 Cf * (s - u)) * (s - u) ≤ max P Q * (21 / 20) * (s - u) := by
    apply mul_le_mul_of_nonneg_right _ hδ
    exact mul_le_mul_of_nonneg_left hexp hM
  have hVe : max 1 Cf * (max P Q * Real.exp (max 1 Cf * (s - u))) * (s - u) ≤
      max 1 Cf * (max P Q * (21 / 20)) * (s - u) := by
    apply mul_le_mul_of_nonneg_right _ hδ
    apply mul_le_mul_of_nonneg_left _ hK0
    exact mul_le_mul_of_nonneg_left hexp hM
  constructor
  · have hn := vp_norm_split ((ref φ t₀ s z).1 - (ref φ t₀ s z').1)
      ((ref φ t₀ u z).1 - (ref φ t₀ u z').1)
    linarith [key.1]
  · have hn := vp_norm_split ((ref φ t₀ s z).2 - (ref φ t₀ s z').2)
      ((ref φ t₀ u z).2 - (ref φ t₀ u z').2)
    linarith [key.2]

/-- Comparison of a characteristic with a straight line from the time `u` to `s`. -/
lemma vp_compare_straight (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ)
    (ht₀ : t₀ ∈ paddedWindow T pad) (z : Phase) (p1 p2 : Pos) (u s P Q : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hus : u ≤ s)
    (hW : ∀ w ∈ Icc u s, t₀ + w ∈ paddedWindow T pad)
    (h1 : ‖(ref φ t₀ u z).1 - (p1 + u • p2)‖ ≤ P)
    (h2 : ‖(ref φ t₀ u z).2 - p2‖ ≤ Q) :
    ‖(ref φ t₀ s z).2 - p2‖ ≤ Q + Cf * (s - u) ∧
      ‖(ref φ t₀ s z).1 - (p1 + s • p2)‖ ≤ P + (Q + Cf * (s - u)) * (s - u) := by
  have hδ : 0 ≤ s - u := by linarith
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hd : ∀ r ∈ Icc u s, HasDerivAt (fun w => ref φ t₀ w z)
      ((ref φ t₀ r z).2, RepulsiveChaos.E f (t₀ + r) (ref φ t₀ r z).1) r :=
    fun r hr => sp_ref_deriv T pad f φ hφ t₀ r ht₀ (hW r hr) z
  have hg2 : ∀ r ∈ Icc u s, HasDerivWithinAt (fun w => (ref φ t₀ w z).2 - p2)
      (RepulsiveChaos.E f (t₀ + r) (ref φ t₀ r z).1) (Icc u s) r := fun r hr =>
    (((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r (hd r hr)).sub_const p2).hasDerivWithinAt
  have hgb : ∀ r ∈ Icc u s, ‖RepulsiveChaos.E f (t₀ + r) (ref φ t₀ r z).1‖ ≤ Cf := fun r hr =>
    vp_E_bound T pad Cf cf f hf (t₀ + r) (hW r hr) _
  have hu : u ∈ Icc u s := ⟨le_refl u, hus⟩
  have hg2c : ∀ r ∈ Icc u s, ‖((ref φ t₀ r z).2 - p2) - ((ref φ t₀ u z).2 - p2)‖ ≤ Cf * (r - u) := by
    intro r hr
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun w => (ref φ t₀ w z).2 - p2)
      (hg2) (fun r hr => hgb r hr) (convex_Icc u s) hu hr
    try dsimp only at this
    rwa [Real.norm_of_nonneg (by linarith [hr.1])] at this
  have hgV : ∀ r ∈ Icc u s, ‖(ref φ t₀ r z).2 - p2‖ ≤ Q + Cf * (s - u) := by
    intro r hr
    have h := hg2c r hr
    have hru : r - u ≤ s - u := by linarith [hr.2]
    have h3 : Cf * (r - u) ≤ Cf * (s - u) := mul_le_mul_of_nonneg_left hru hCf
    have h4 := vp_norm_split ((ref φ t₀ r z).2 - p2) ((ref φ t₀ u z).2 - p2)
    linarith
  have hs : s ∈ Icc u s := ⟨hus, le_refl s⟩
  have hvel : ‖(ref φ t₀ s z).2 - p2‖ ≤ Q + Cf * (s - u) := hgV s hs
  refine ⟨hvel, ?_⟩
  have hp : ∀ r : ℝ, HasDerivAt (fun w : ℝ => p1 + w • p2) p2 r := fun r => by
    simpa using ((hasDerivAt_id r).smul_const p2).const_add p1
  have hg1 : ∀ r ∈ Icc u s, HasDerivWithinAt (fun w => (ref φ t₀ w z).1 - (p1 + w • p2))
      ((ref φ t₀ r z).2 - p2) (Icc u s) r := fun r hr =>
    (((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r (hd r hr)).sub (hp r)).hasDerivWithinAt
  have hb1 : ∀ r ∈ Icc u s, ‖(ref φ t₀ r z).2 - p2‖ ≤ Q + Cf * (s - u) := hgV
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => (ref φ t₀ w z).1 - (p1 + w • p2)) hg1 hb1 (convex_Icc u s) hu hs
  try dsimp only at key
  have h5 := vp_norm_split ((ref φ t₀ s z).1 - (p1 + s • p2)) ((ref φ t₀ u z).1 - (p1 + u • p2))
  have h6 : ‖(ref φ t₀ s z).1 - (p1 + s • p2) - ((ref φ t₀ u z).1 - (p1 + u • p2))‖ ≤
      (Q + Cf * (s - u)) * ‖s - u‖ := key
  rw [Real.norm_of_nonneg hδ] at h6
  linarith

/-- The density bound with the decay in the velocity. -/
lemma vp_dens_exp (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (t : ℝ) (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z ≤ Cf * Real.exp (-cf * ‖z.2‖) := by
  have hb := hf.density_derivatives t ht z 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t ht z).le] at hb
  refine hb.trans ?_
  apply mul_le_mul_of_nonneg_left _ hf.C_pos.le
  apply Real.exp_le_exp.2
  have h1 : 0 ≤ cf * ‖z.1‖ := mul_nonneg hf.c_pos.le (norm_nonneg _)
  have e : -cf * (‖z.1‖ + ‖z.2‖) = -cf * ‖z.2‖ - cf * ‖z.1‖ := by ring
  rw [e]
  linarith

/-- The mass of a box of radii `ρ1, ρ2` around a fixed phase point, at a time of the reference flow. -/
lemma vp_box_mass (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (s : ℝ) (hs : t₀ + s ∈ Icc (-pad / 2) (T + pad / 2))
    (c : Phase) (ρ1 ρ2 : ℝ) (h1 : 0 ≤ ρ1) (h2 : 0 ≤ ρ2) :
    markLaw f t₀ {z | ‖(ref φ t₀ s z).1 - c.1‖ ≤ ρ1 ∧ ‖(ref φ t₀ s z).2 - c.2‖ ≤ ρ2} ≤
      ENNReal.ofReal (Cf * (sp_C0 * ρ1 ^ 3) * (sp_C0 * ρ2 ^ 3)) := by
  have hset : {z : Phase | ‖(ref φ t₀ s z).1 - c.1‖ ≤ ρ1 ∧ ‖(ref φ t₀ s z).2 - c.2‖ ≤ ρ2} =
      (fun z => ref φ t₀ s z) ⁻¹' (Metric.closedBall c.1 ρ1 ×ˢ Metric.closedBall c.2 ρ2) := by
    ext z
    simp only [mem_setOf_eq, mem_preimage, mem_prod, Metric.mem_closedBall, dist_eq_norm]
  have hS : MeasurableSet (Metric.closedBall c.1 ρ1 ×ˢ Metric.closedBall c.2 ρ2) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  rw [hset, vp_ref_mass T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ s hs _ hS]
  have hwin : t₀ + s ∈ paddedWindow T pad := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have ha : 0 ≤ sp_C0 * ρ1 ^ 3 := mul_nonneg sp_C0_nonneg (pow_nonneg h1 3)
  calc CoulombCutoff.initialMeasure (f (t₀ + s))
        (Metric.closedBall c.1 ρ1 ×ˢ Metric.closedBall c.2 ρ2)
      ≤ ENNReal.ofReal Cf * volume (Metric.closedBall c.1 ρ1 ×ˢ Metric.closedBall c.2 ρ2) :=
        sp_init_le (f (t₀ + s)) Cf (fun z => sp_density_le T pad Cf cf f hf (t₀ + s) hwin z) _
    _ = ENNReal.ofReal (Cf * ((sp_C0 * ρ1 ^ 3) * (sp_C0 * ρ2 ^ 3))) := by
        rw [sp_vol_box c ρ1 ρ2 h1 h2, ENNReal.ofReal_mul hCf, ENNReal.ofReal_mul ha]
    _ = ENNReal.ofReal (Cf * (sp_C0 * ρ1 ^ 3) * (sp_C0 * ρ2 ^ 3)) := by ring_nf

/-- The velocity-free bound: the mass of the position ball of radius `ρ1` around `c`. -/
lemma vp_box_marg (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (s : ℝ) (hs : t₀ + s ∈ Icc (-pad / 2) (T + pad / 2))
    (c : Pos) (ρ1 : ℝ) (h1 : 0 ≤ ρ1) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-cf * ‖v‖)) ≤ ENNReal.ofReal M) :
    markLaw f t₀ {z | ‖(ref φ t₀ s z).1 - c‖ ≤ ρ1} ≤
      ENNReal.ofReal (Cf * M * (sp_C0 * ρ1 ^ 3)) := by
  have hset : {z : Phase | ‖(ref φ t₀ s z).1 - c‖ ≤ ρ1} =
      (fun z => ref φ t₀ s z) ⁻¹' (Metric.closedBall c ρ1 ×ˢ (univ : Set Pos)) := by
    ext z
    simp only [mem_setOf_eq, mem_preimage, mem_prod, Metric.mem_closedBall, dist_eq_norm,
      mem_univ, and_true]
  have hS : MeasurableSet (Metric.closedBall c ρ1 ×ˢ (univ : Set Pos)) :=
    measurableSet_closedBall.prod MeasurableSet.univ
  have hwin : t₀ + s ∈ paddedWindow T pad := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hCf : 0 ≤ Cf := hf.C_pos.le
  rw [hset, vp_ref_mass T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ s hs _ hS]
  unfold CoulombCutoff.initialMeasure
  have hMarg := vp_marg Cf cf M hCf (f (t₀ + s))
    (fun z => ⟨(hf.positive _ hwin z).le, vp_dens_exp T pad Cf cf f hf (t₀ + s) hwin z⟩)
    (Metric.closedBall c ρ1) measurableSet_closedBall hM
  unfold CoulombCutoff.initialMeasure at hMarg
  refine hMarg.trans_eq ?_
  rw [vp_vol_ball c ρ1 h1, ENNReal.ofReal_mul (mul_nonneg hCf hM0)]

/-- Constants of the mesh: the step is `c B / U`, with `c` small. -/
noncomputable def vp_c (K Cf : ℝ) : ℝ :=
  min (1 / (2 * (max 1 Cf + 1) * (K + 1))) (1 / (42 * max 1 Cf))

lemma vp_c_pos (K Cf : ℝ) (hK : 0 < K) (hCf : 0 ≤ Cf) : 0 < vp_c K Cf := by
  unfold vp_c
  have h1 : 0 ≤ max 1 Cf := le_trans zero_le_one (le_max_left _ _)
  apply lt_min
  · positivity
  · positivity

lemma vp_c_le_A (K Cf : ℝ) : vp_c K Cf ≤ 1 / (2 * (max 1 Cf + 1) * (K + 1)) := min_le_left _ _

lemma vp_c_le_B (K Cf : ℝ) : vp_c K Cf ≤ 1 / (42 * max 1 Cf) := min_le_right _ _

/-- The elementary inequalities on the mesh constants, `B ≤ U`. -/
lemma vp_const_ok (K Cf B U : ℝ) (hK : 0 < K) (hCf : 0 ≤ Cf) (hB : 0 < B) (hU : 0 < U)
    (hBU : B ≤ U) :
    max 1 Cf * (vp_c K Cf * B / U) ≤ 1 / 21 ∧
    B + max B (K * U) * (21 / 20) * (vp_c K Cf * B / U) ≤ 2 * B ∧
    K * U + max 1 Cf * (max B (K * U) * (21 / 20)) * (vp_c K Cf * B / U) ≤ (K + 1) * U ∧
    (B ≤ U ^ 2 → K * U + Cf * (vp_c K Cf * B / U) ≤ (K + 1) * U ∧
      B + (K * U + Cf * (vp_c K Cf * B / U)) * (vp_c K Cf * B / U) ≤ 2 * B) := by
  have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf
  have hcA : vp_c K Cf * (2 * (max 1 Cf + 1) * (K + 1)) ≤ 1 := by
    have := vp_c_le_A K Cf
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  have hcB : vp_c K Cf * (42 * max 1 Cf) ≤ 1 := by
    have := vp_c_le_B K Cf
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  set c := vp_c K Cf with hc
  set K' := max 1 Cf with hK'
  have hK1 : 1 ≤ K' := le_max_left _ _
  have hKc : Cf ≤ K' := le_max_right _ _
  have hK0' : 0 ≤ K' := by linarith
  have hKc1 : K' * c ≤ 1 / 42 := by nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  set σ := c * B / U with hσ
  have hσ' : σ = c * (B / U) := by rw [hσ]; ring
  have hη1 : B / U ≤ 1 := (div_le_one hU).2 hBU
  have hη0 : 0 < B / U := div_pos hB hU
  have hσpos : 0 < σ := by rw [hσ']; positivity
  have hBσ : σ * U = c * B := by rw [hσ]; field_simp
  have hcK : (1 + K) * c ≤ 1 / 4 := by nlinarith
  have hmaxU : max B (K * U) ≤ U * (1 + K) := by
    apply max_le
    · nlinarith
    · nlinarith
  have hmσ : max B (K * U) * σ ≤ (1 + K) * c * B := by
    calc max B (K * U) * σ ≤ (U * (1 + K)) * σ := mul_le_mul_of_nonneg_right hmaxU hσpos.le
      _ = (1 + K) * (σ * U) := by ring
      _ = (1 + K) * c * B := by rw [hBσ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc K' * σ = (K' * c) * (B / U) := by rw [hσ']; ring
      _ ≤ (K' * c) * 1 := mul_le_mul_of_nonneg_left hη1 (by positivity)
      _ ≤ 1 / 21 := by linarith
  · have h1 : max B (K * U) * (21 / 20) * σ ≤ B / 4 * (21 / 20) * 4 := by
      have := mul_le_mul_of_nonneg_left hmσ (by norm_num : (0:ℝ) ≤ 21 / 20)
      nlinarith
    nlinarith
  · have hKK : K' * ((1 + K) * c) ≤ 1 / 2 := by nlinarith
    have h1 : K' * (max B (K * U) * (21 / 20) * σ) ≤ K' * ((21 / 20) * ((1 + K) * c * B)) := by
      apply mul_le_mul_of_nonneg_left _ hK0'
      nlinarith
    nlinarith
  · intro hB2
    constructor
    · have hσU : σ ≤ c * U := by
        rw [hσ']
        have : B / U ≤ U := by rw [div_le_iff₀ hU]; nlinarith
        nlinarith
      have hCfσ : Cf * σ ≤ U := by
        have : Cf * σ ≤ K' * c * U := by
          calc Cf * σ ≤ K' * σ := mul_le_mul_of_nonneg_right hKc (by positivity)
            _ ≤ K' * (c * U) := mul_le_mul_of_nonneg_left hσU (by positivity)
            _ = K' * c * U := by ring
        nlinarith
      linarith
    · have hσ2 : σ * σ ≤ c * c * B := by
        have hBU2 : B / U ≤ 1 := hη1
        have : σ * σ = c * c * (B / U) * (B / U) := by rw [hσ']; ring
        rw [this]
        have hq : (B / U) * (B / U) ≤ B := by
          have : (B / U) * (B / U) = B * (B / U^2) := by field_simp
          rw [this]
          apply mul_le_of_le_one_right hB.le
          rw [div_le_one (by positivity)]; exact hB2
        nlinarith [mul_nonneg (mul_nonneg hc0.le hc0.le) hη0.le]
      have hKσ : (K * U) * σ = K * c * B := by
        calc (K * U) * σ = K * (σ * U) := by ring
          _ = K * c * B := by rw [hBσ]; ring
      have hsum : (K * U + Cf * σ) * σ ≤ B := by
        have e : (K * U + Cf * σ) * σ = K * c * B + Cf * (σ * σ) := by rw [← hKσ]; ring
        rw [e]
        have h2 : Cf * (σ * σ) ≤ K' * (c * c * B) := by
          calc Cf * (σ * σ) ≤ K' * (σ * σ) := mul_le_mul_of_nonneg_right hKc (by positivity)
            _ ≤ K' * (c * c * B) := mul_le_mul_of_nonneg_left hσ2 hK0'
            _ = K' * (c * c * B) := rfl
        have h3 : K * c * B + K' * (c * c * B) ≤ B := by
          have : (K * c + K' * (c * c)) * B ≤ 1 * B := mul_le_mul_of_nonneg_right (by nlinarith) hB.le
          nlinarith
        nlinarith
      linarith

/-- The mesh index: a point `s` of the grid `start + j σ` in `[u, u + σ]`. -/
lemma vp_mesh_index (start len σ u : ℝ) (hσ : 0 < σ) (hu0 : start ≤ u) (hu1 : u ≤ start + len) :
    ∃ j : ℕ, j ≤ ⌈len / σ⌉₊ ∧ u ≤ start + j * σ ∧ start + j * σ ≤ u + σ := by
  refine ⟨⌈(u - start) / σ⌉₊, ?_, ?_, ?_⟩
  · apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hσ.le
    linarith
  · have h := Nat.le_ceil ((u - start) / σ)
    rw [div_le_iff₀ hσ] at h
    linarith
  · have h := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hu0) hσ.le)
    have h2 : (⌈(u - start) / σ⌉₊ : ℝ) * σ < (u - start) + σ := by
      have := mul_lt_mul_of_pos_right h hσ
      rw [add_mul, div_mul_cancel₀ _ hσ.ne', one_mul] at this
      linarith
    linarith

/-- The number of grid points is at most `3x` when `x ≥ 1`. -/
lemma vp_mesh_count (x : ℝ) (hx : 1 ≤ x) : ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * x := by
  have h := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ x)
  push_cast
  linarith

/-- Covering of the one-visit set by the boxes at the grid points. -/
lemma vp_test_cover (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (hpad : 0 < pad) (hT : 0 < T) (H : ℝ) (hH4 : 4 * H ≤ pad / 2) (hH1 : H ≤ 1 / 21)
    (K : ℝ) (hK : 0 < K) (τ : VisitTest)
    (hpath : (∃ zs : Phase, τ.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ.path = (fun u => (p1 + u • p2, p2)) ∧ τ.B ≤ τ.U ^ 2))
    (hB : 0 < τ.B) (hU : 0 < τ.U) (hs0 : 0 ≤ τ.start) (hslab : τ.start + τ.len ≤ 3 * H)
    (hmesh : τ.B / τ.U ≤ τ.len) :
    {z | ∃ u, τ.Hit φ t₀ K u z} ⊆
      ⋃ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
        {z | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).1 -
            (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B ∧
          ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).2 -
            (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U} := by
  intro z hz
  obtain ⟨u, hu⟩ := hz
  obtain ⟨⟨hu0, hu1⟩, hb1, hb2⟩ := hu
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf
  have hcB' : vp_c K Cf * (42 * max 1 Cf) ≤ 1 := by
    have := vp_c_le_B K Cf
    rwa [le_div_iff₀ (by positivity)] at this
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hc42 : vp_c K Cf ≤ 1 / 42 := by nlinarith
  have hlen : τ.len ≤ 3 * H := by linarith
  have hη : τ.B / τ.U ≤ 1 := by linarith [hmesh, hlen, hH1]
  have hBU : τ.B ≤ τ.U := (div_le_one hU).1 hη
  obtain ⟨hcon1, hcon2, hcon3, hcon4⟩ :=
    vp_const_ok K Cf τ.B τ.U hK hCf hB hU hBU
  set σ := vp_c K Cf * τ.B / τ.U with hσdef
  have hσpos : 0 < σ := div_pos (mul_pos hc0 hB) hU
  have hσ' : σ = vp_c K Cf * (τ.B / τ.U) := by rw [hσdef]; ring
  have hσH : σ ≤ H := by
    have h1 : τ.B / τ.U ≤ τ.len := hmesh
    have h2 : vp_c K Cf * (τ.B / τ.U) ≤ (1 / 42) * (3 * H) := by
      apply mul_le_mul hc42 (by linarith) (by positivity) (by norm_num)
    linarith
  obtain ⟨j, hj, hju, hjσ⟩ := vp_mesh_index τ.start τ.len σ u hσpos hu0 hu1
  refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), ?_⟩
  set s := τ.start + (j : ℝ) * σ with hsdef
  have hus : u ≤ s := hju
  have hsu : s - u ≤ σ := by linarith
  have hsu0 : 0 ≤ s - u := by linarith
  have hsH : s ≤ 4 * H := by linarith
  have hW : ∀ w ∈ Icc u s, t₀ + w ∈ paddedWindow T pad := fun w hw =>
    ⟨by linarith [ht₀.1, hw.1, hu0], by linarith [ht₀.2, hw.2, hsH]⟩
  have ht₀p : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hK1' : 0 ≤ max 1 Cf := by linarith
  have hsm : max 1 Cf * (s - u) ≤ 1 / 21 := by
    have := mul_le_mul_of_nonneg_left hsu hK1'
    linarith
  rcases hpath with ⟨zs, hzs⟩ | ⟨p1, p2, hp, hBU2⟩
  · have e1 : (τ.path u).1 = (ref φ t₀ u zs).1 := by rw [hzs]
    have e1s : (τ.path s).1 = (ref φ t₀ s zs).1 := by rw [hzs]
    have e2s : (τ.path s).2 = (ref φ t₀ s zs).2 := by rw [hzs]
    have hb1' : ‖(ref φ t₀ u z).1 - (ref φ t₀ u zs).1‖ ≤ τ.B := by
      rw [norm_sub_rev, ← e1]; exact hb1
    have hb2' : ‖(ref φ t₀ u z).2 - (ref φ t₀ u zs).2‖ ≤ K * τ.U := by
      have e2 : (τ.path u).2 = (ref φ t₀ u zs).2 := by rw [hzs]
      rw [norm_sub_rev, ← e2]; exact hb2
    obtain ⟨c1, c2⟩ := vp_compare_char T pad Cf cf f hf φ hφ t₀ ht₀p z zs u s τ.B (K * τ.U)
      hB.le (by positivity) hus hsm hW hb1' hb2'
    rw [e1s, e2s]
    constructor
    · have hm : max τ.B (K * τ.U) * (21 / 20) * (s - u) ≤ max τ.B (K * τ.U) * (21 / 20) * σ :=
        mul_le_mul_of_nonneg_left hsu (by positivity)
      linarith [c1, hcon2]
    · have hm : max 1 Cf * (max τ.B (K * τ.U) * (21 / 20)) * (s - u) ≤
          max 1 Cf * (max τ.B (K * τ.U) * (21 / 20)) * σ :=
        mul_le_mul_of_nonneg_left hsu (by positivity)
      linarith [c2, hcon3]
  · have e1 : (τ.path u).1 = p1 + u • p2 := by rw [hp]
    have e2 : (τ.path u).2 = p2 := by rw [hp]
    have e1s : (τ.path s).1 = p1 + s • p2 := by rw [hp]
    have e2s : (τ.path s).2 = p2 := by rw [hp]
    have h1' : ‖(ref φ t₀ u z).1 - (p1 + u • p2)‖ ≤ τ.B := by
      rw [norm_sub_rev, ← e1]; exact hb1
    have h2' : ‖(ref φ t₀ u z).2 - p2‖ ≤ K * τ.U := by
      rw [norm_sub_rev, ← e2]; exact hb2
    obtain ⟨c1, c2⟩ := vp_compare_straight T pad Cf cf f hf φ hφ t₀ ht₀p z p1 p2 u s τ.B
      (K * τ.U) hB.le (by positivity) hus hW h1' h2'
    obtain ⟨hv, hpos⟩ := hcon4 hBU2
    rw [e1s, e2s]
    constructor
    · have hm : (K * τ.U + Cf * (s - u)) * (s - u) ≤ (K * τ.U + Cf * σ) * σ :=
        mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hsu hCf]) hsu hsu0
          (add_nonneg (mul_nonneg hK.le hU.le) (mul_nonneg hCf hσpos.le))
      linarith [c2]
    · have : Cf * (s - u) ≤ Cf * σ := mul_le_mul_of_nonneg_left hsu hCf
      linarith [c1]

/-- The grid point of a visit: a grid time in `[u, u + σ]` at which the box is hit. -/
lemma vp_hit_grid (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (hpad : 0 < pad) (hT : 0 < T) (H : ℝ) (hH4 : 4 * H ≤ pad / 2) (hH1 : H ≤ 1 / 21)
    (K : ℝ) (hK : 0 < K) (τ : VisitTest)
    (hpath : (∃ zs : Phase, τ.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ.path = (fun u => (p1 + u • p2, p2)) ∧ τ.B ≤ τ.U ^ 2))
    (hB : 0 < τ.B) (hU : 0 < τ.U) (hs0 : 0 ≤ τ.start) (hslab : τ.start + τ.len ≤ 3 * H)
    (hmesh : τ.B / τ.U ≤ τ.len) (z : Phase) (u : ℝ) (hu : τ.Hit φ t₀ K u z) :
    ∃ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
      0 ≤ τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U) ∧
      τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U) ≤ 4 * H ∧
      u ≤ τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U) ∧
      τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U) ≤ u + vp_c K Cf * τ.B / τ.U ∧
      ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).1 -
          (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B ∧
        ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).2 -
          (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U := by
  obtain ⟨⟨hu0, hu1⟩, hb1, hb2⟩ := hu
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf
  have hcB' : vp_c K Cf * (42 * max 1 Cf) ≤ 1 := by
    have := vp_c_le_B K Cf
    rwa [le_div_iff₀ (by positivity)] at this
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hc42 : vp_c K Cf ≤ 1 / 42 := by nlinarith
  have hlen : τ.len ≤ 3 * H := by linarith
  have hη : τ.B / τ.U ≤ 1 := by linarith [hmesh, hlen, hH1]
  have hBU : τ.B ≤ τ.U := (div_le_one hU).1 hη
  obtain ⟨hcon1, hcon2, hcon3, hcon4⟩ :=
    vp_const_ok K Cf τ.B τ.U hK hCf hB hU hBU
  set σ := vp_c K Cf * τ.B / τ.U with hσdef
  have hσpos : 0 < σ := div_pos (mul_pos hc0 hB) hU
  have hσ' : σ = vp_c K Cf * (τ.B / τ.U) := by rw [hσdef]; ring
  have hσH : σ ≤ H := by
    have h1 : τ.B / τ.U ≤ τ.len := hmesh
    have h2 : vp_c K Cf * (τ.B / τ.U) ≤ (1 / 42) * (3 * H) := by
      apply mul_le_mul hc42 (by linarith) (by positivity) (by norm_num)
    linarith
  obtain ⟨j, hj, hju, hjσ⟩ := vp_mesh_index τ.start τ.len σ u hσpos hu0 hu1
  refine ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), by linarith, by linarith, hju, hjσ, ?_⟩
  set s := τ.start + (j : ℝ) * σ with hsdef
  have hus : u ≤ s := hju
  have hsu : s - u ≤ σ := by linarith
  have hsu0 : 0 ≤ s - u := by linarith
  have hsH : s ≤ 4 * H := by linarith
  have hW : ∀ w ∈ Icc u s, t₀ + w ∈ paddedWindow T pad := fun w hw =>
    ⟨by linarith [ht₀.1, hw.1, hu0], by linarith [ht₀.2, hw.2, hsH]⟩
  have ht₀p : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hK1' : 0 ≤ max 1 Cf := by linarith
  have hsm : max 1 Cf * (s - u) ≤ 1 / 21 := by
    have := mul_le_mul_of_nonneg_left hsu hK1'
    linarith
  rcases hpath with ⟨zs, hzs⟩ | ⟨p1, p2, hp, hBU2⟩
  · have e1 : (τ.path u).1 = (ref φ t₀ u zs).1 := by rw [hzs]
    have e1s : (τ.path s).1 = (ref φ t₀ s zs).1 := by rw [hzs]
    have e2s : (τ.path s).2 = (ref φ t₀ s zs).2 := by rw [hzs]
    have hb1' : ‖(ref φ t₀ u z).1 - (ref φ t₀ u zs).1‖ ≤ τ.B := by
      rw [norm_sub_rev, ← e1]; exact hb1
    have hb2' : ‖(ref φ t₀ u z).2 - (ref φ t₀ u zs).2‖ ≤ K * τ.U := by
      have e2 : (τ.path u).2 = (ref φ t₀ u zs).2 := by rw [hzs]
      rw [norm_sub_rev, ← e2]; exact hb2
    obtain ⟨c1, c2⟩ := vp_compare_char T pad Cf cf f hf φ hφ t₀ ht₀p z zs u s τ.B (K * τ.U)
      hB.le (by positivity) hus hsm hW hb1' hb2'
    rw [e1s, e2s]
    constructor
    · have hm : max τ.B (K * τ.U) * (21 / 20) * (s - u) ≤ max τ.B (K * τ.U) * (21 / 20) * σ :=
        mul_le_mul_of_nonneg_left hsu (by positivity)
      linarith [c1, hcon2]
    · have hm : max 1 Cf * (max τ.B (K * τ.U) * (21 / 20)) * (s - u) ≤
          max 1 Cf * (max τ.B (K * τ.U) * (21 / 20)) * σ :=
        mul_le_mul_of_nonneg_left hsu (by positivity)
      linarith [c2, hcon3]
  · have e1 : (τ.path u).1 = p1 + u • p2 := by rw [hp]
    have e2 : (τ.path u).2 = p2 := by rw [hp]
    have e1s : (τ.path s).1 = p1 + s • p2 := by rw [hp]
    have e2s : (τ.path s).2 = p2 := by rw [hp]
    have h1' : ‖(ref φ t₀ u z).1 - (p1 + u • p2)‖ ≤ τ.B := by
      rw [norm_sub_rev, ← e1]; exact hb1
    have h2' : ‖(ref φ t₀ u z).2 - p2‖ ≤ K * τ.U := by
      rw [norm_sub_rev, ← e2]; exact hb2
    obtain ⟨c1, c2⟩ := vp_compare_straight T pad Cf cf f hf φ hφ t₀ ht₀p z p1 p2 u s τ.B
      (K * τ.U) hB.le (by positivity) hus hW h1' h2'
    obtain ⟨hv, hpos⟩ := hcon4 hBU2
    rw [e1s, e2s]
    constructor
    · have hm : (K * τ.U + Cf * (s - u)) * (s - u) ≤ (K * τ.U + Cf * σ) * σ :=
        mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hsu hCf]) hsu hsu0
          (add_nonneg (mul_nonneg hK.le hU.le) (mul_nonneg hCf hσpos.le))
      linarith [c2]
    · have : Cf * (s - u) ≤ Cf * σ := mul_le_mul_of_nonneg_left hsu hCf
      linarith [c1]

/-- The constant of one box. -/
noncomputable def vp_Cbox (K Cf M : ℝ) : ℝ := 8 * Cf * sp_C0 * (sp_C0 * (K + 1) ^ 3 + M)

/-- The constant of the one-visit bound. -/
noncomputable def vp_C1 (K Cf M : ℝ) : ℝ := 3 * vp_Cbox K Cf M / vp_c K Cf

/-- One box of the cover has mass `C B^3 min(1, U^3)`. -/
lemma vp_box_bound (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (s : ℝ) (hs : t₀ + s ∈ Icc (-pad / 2) (T + pad / 2))
    (K M : ℝ) (hK : 0 ≤ K) (hM0 : 0 ≤ M)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-cf * ‖v‖)) ≤ ENNReal.ofReal M)
    (c : Phase) (B U : ℝ) (hB : 0 < B) (hU : 0 < U) :
    markLaw f t₀ {z | ‖(ref φ t₀ s z).1 - c.1‖ ≤ 2 * B ∧ ‖(ref φ t₀ s z).2 - c.2‖ ≤ (K + 1) * U} ≤
      ENNReal.ofReal (vp_Cbox K Cf M * B ^ 3 * min 1 (U ^ 3)) := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hsC := sp_C0_nonneg
  rcases le_total U 1 with hU1 | hU1
  · rw [min_eq_right (pow_le_one₀ hU.le hU1)]
    refine (vp_box_mass T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ s hs c (2 * B) ((K + 1) * U)
      (by linarith) (mul_nonneg (by linarith) hU.le)).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : vp_Cbox K Cf M * B ^ 3 * U ^ 3 = Cf * (sp_C0 * (2 * B) ^ 3) * (sp_C0 * ((K + 1) * U) ^ 3)
        + 8 * Cf * sp_C0 * M * (B ^ 3 * U ^ 3) := by
      unfold vp_Cbox; ring
    have hx : 0 ≤ 8 * Cf * sp_C0 * M * (B ^ 3 * U ^ 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf) hsC) hM0)
        (mul_nonneg (pow_nonneg hB.le 3) (pow_nonneg hU.le 3))
    rw [e]
    linarith
  · rw [min_eq_left (one_le_pow₀ hU1)]
    calc markLaw f t₀ {z | ‖(ref φ t₀ s z).1 - c.1‖ ≤ 2 * B ∧ ‖(ref φ t₀ s z).2 - c.2‖ ≤ (K + 1) * U}
        ≤ markLaw f t₀ {z | ‖(ref φ t₀ s z).1 - c.1‖ ≤ 2 * B} :=
          measure_mono (fun z hz => hz.1)
      _ ≤ ENNReal.ofReal (Cf * M * (sp_C0 * (2 * B) ^ 3)) :=
          vp_box_marg T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ s hs c.1 (2 * B) (by linarith) M hM0 hM
      _ ≤ ENNReal.ofReal (vp_Cbox K Cf M * B ^ 3 * 1) := by
          apply ENNReal.ofReal_le_ofReal
          have e : vp_Cbox K Cf M * B ^ 3 * 1 = Cf * M * (sp_C0 * (2 * B) ^ 3)
              + 8 * Cf * sp_C0 * sp_C0 * (K + 1) ^ 3 * B ^ 3 := by
            unfold vp_Cbox; ring
          have hx : 0 ≤ 8 * Cf * sp_C0 * sp_C0 * (K + 1) ^ 3 * B ^ 3 := by
            apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf)
              hsC) hsC) (pow_nonneg (by linarith) 3)) (pow_nonneg hB.le 3)
          rw [e]
          linarith

/-- The grid points of a test lie in `[start, start + len + σ]`. -/
lemma vp_grid_bound (start len σ : ℝ) (j : ℕ) (hσ : 0 < σ) (hlen : 0 ≤ len)
    (hj : j ∈ Finset.range (⌈len / σ⌉₊ + 1)) :
    start + (j : ℝ) * σ ≤ start + len + σ := by
  have hj' : j ≤ ⌈len / σ⌉₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h1 : (j : ℝ) ≤ ⌈len / σ⌉₊ := by exact_mod_cast hj'
  have h2 : (⌈len / σ⌉₊ : ℝ) < len / σ + 1 := Nat.ceil_lt_add_one (div_nonneg hlen hσ.le)
  have h3 : (j : ℝ) < len / σ + 1 := lt_of_le_of_lt h1 h2
  have h4 : (j : ℝ) * σ ≤ (len / σ + 1) * σ := mul_le_mul_of_nonneg_right h3.le hσ.le
  have h5 : (len / σ + 1) * σ = len + σ := by
    rw [add_mul, div_mul_cancel₀ _ hσ.ne', one_mul]
  linarith

/-- The one-visit bound for one test. -/
lemma vp_one_visit_test (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (hpad : 0 < pad) (hT : 0 < T) (H : ℝ) (hH4 : 4 * H ≤ pad / 2) (hH1 : H ≤ 1 / 21)
    (K : ℝ) (hK : 0 < K) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-cf * ‖v‖)) ≤ ENNReal.ofReal M)
    (τ : VisitTest)
    (hpath : (∃ zs : Phase, τ.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ.path = (fun u => (p1 + u • p2, p2)) ∧ τ.B ≤ τ.U ^ 2))
    (hB : 0 < τ.B) (hU : 0 < τ.U) (hs0 : 0 ≤ τ.start) (hslab : τ.start + τ.len ≤ 3 * H)
    (hmesh : τ.B / τ.U ≤ τ.len) :
    markLaw f t₀ {z | ∃ u, τ.Hit φ t₀ K u z} ≤ ENNReal.ofReal (vp_C1 K Cf M * τ.mean) := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf
  have hcB' : vp_c K Cf * (42 * max 1 Cf) ≤ 1 := by
    have := vp_c_le_B K Cf
    rwa [le_div_iff₀ (by positivity)] at this
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hc42 : vp_c K Cf ≤ 1 / 42 := by nlinarith
  have hlen : τ.len ≤ 3 * H := by linarith
  have hη : τ.B / τ.U ≤ 1 := by linarith [hmesh, hlen, hH1]
  have hBU : τ.B ≤ τ.U := (div_le_one hU).1 hη
  have hlen0 : 0 ≤ τ.len := le_trans (div_nonneg hB.le hU.le) hmesh
  have hcover := vp_test_cover T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT H hH4 hH1 K hK τ hpath
    hB hU hs0 hslab hmesh
  have hσpos : 0 < vp_c K Cf * τ.B / τ.U := div_pos (mul_pos hc0 hB) hU
  have hσ' : vp_c K Cf * τ.B / τ.U = vp_c K Cf * (τ.B / τ.U) := by ring
  have hσH : vp_c K Cf * τ.B / τ.U ≤ H := by
    rw [hσ']
    have h2 : vp_c K Cf * (τ.B / τ.U) ≤ (1 / 42) * (3 * H) :=
      mul_le_mul hc42 (by linarith) (div_nonneg hB.le hU.le) (by norm_num)
    linarith
  have hσlen : vp_c K Cf * τ.B / τ.U ≤ τ.len := by
    rw [hσ']
    have h2 : vp_c K Cf * (τ.B / τ.U) ≤ (1 / 42) * τ.len :=
      mul_le_mul hc42 hmesh (div_nonneg hB.le hU.le) (by norm_num)
    linarith
  have hx1 : 1 ≤ τ.len / (vp_c K Cf * τ.B / τ.U) := (one_le_div hσpos).2 hσlen
  have hwin : ∀ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
      t₀ + (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) ∈ Icc (-pad / 2) (T + pad / 2) := by
    intro j hj
    have hg := vp_grid_bound τ.start τ.len _ j hσpos hlen0 hj
    have hj0 : 0 ≤ (j : ℝ) * (vp_c K Cf * τ.B / τ.U) := mul_nonneg (Nat.cast_nonneg _) hσpos.le
    have hs4 : τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U) ≤ 4 * H := by linarith
    exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hX0 : 0 ≤ vp_Cbox K Cf M * τ.B ^ 3 * min 1 (τ.U ^ 3) := by
    have hsC := sp_C0_nonneg
    have hC : 0 ≤ vp_Cbox K Cf M := by
      unfold vp_Cbox
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf) hsC)
        (add_nonneg (mul_nonneg hsC (pow_nonneg (by linarith) 3)) hM0)
    exact mul_nonneg (mul_nonneg hC (pow_nonneg hB.le 3)) (le_min zero_le_one (pow_nonneg hU.le 3))
  have hcard : ((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1 : ℕ) : ℝ) ≤
      3 * (τ.len / (vp_c K Cf * τ.B / τ.U)) := vp_mesh_count _ hx1
  have hkey : 3 * (τ.len / (vp_c K Cf * τ.B / τ.U)) *
      (vp_Cbox K Cf M * τ.B ^ 3 * min 1 (τ.U ^ 3)) = vp_C1 K Cf M * τ.mean := by
    unfold vp_C1 VisitTest.mean
    field_simp
  calc markLaw f t₀ {z | ∃ u, τ.Hit φ t₀ K u z}
      ≤ markLaw f t₀ (⋃ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
          {z | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).1 -
            (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B ∧
          ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).2 -
            (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U}) :=
        measure_mono hcover
    _ ≤ ∑ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
          markLaw f t₀ {z | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).1 -
            (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B ∧
          ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).2 -
            (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
          ENNReal.ofReal (vp_Cbox K Cf M * τ.B ^ 3 * min 1 (τ.U ^ 3)) :=
        Finset.sum_le_sum fun j hj =>
          vp_box_bound T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ _ (hwin j hj) K M hK.le hM0 hM
            (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))) τ.B τ.U hB hU
    _ = ENNReal.ofReal (((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1 : ℕ) : ℝ) *
          (vp_Cbox K Cf M * τ.B ^ 3 * min 1 (τ.U ^ 3))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (vp_C1 K Cf M * τ.mean) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← hkey]
        exact mul_le_mul_of_nonneg_right hcard hX0

end ChaosF.Proofs

end
