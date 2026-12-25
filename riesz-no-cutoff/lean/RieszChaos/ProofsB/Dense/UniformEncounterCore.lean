module

public import RieszChaos.ProofsB.Dense.ShortEncounterMotion

public import RieszChaos.Proofs.TbEnc
public import RieszChaos.ProofsB.InfoGram.EncounterModel

/-! # Uniform core of the encounters between two separated velocity balls -/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

set_option maxHeartbeats 550000 in
/-- The encounter constants can be chosen uniformly on any class with
common field/score bounds, a common local score modulus, and common
upper and lower bounds on the initial transverse pair. -/
theorem dense_uniform_encounter_core_on (T κ Cψ CE Wmax Vmax : ℝ)
    (hT0 : 0<T) (hκ : 0<κ) (hCψ0 : 0≤Cψ) (hCE0 : 0≤CE)
    (hmax : 1≤Wmax) (hVmax₀ : 0≤Vmax) :
    ∃ θ : ℝ, 0<θ ∧ θ<1/100 ∧ ∀ ε : ℝ, 0<ε →
    ∃ δ t₁ c₀ c₁ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧ 0 < t₁ ∧ t₁ ≤ T ∧ t₁ ≤ 1 ∧
      0 < c₀ ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
        (∀ z : Phase, ∀ s∈Icc 0 T,
          HasDerivWithinAt (fun r=>Φ r 0 z) (vlasovField 2 f s (Φ s 0 z)) (Icc 0 T) s) →
        (∀ z : Phase,ContinuousOn (fun s=>velocityScore f s (Φ s 0 z)) (Icc 0 T)) →
        (∀ z : Phase,∀ t∈Icc 0 T,IntervalIntegrable (fun s =>
          ⟪velocityScore f s (Φ s 0 z),rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ) volume 0 t) →
        ∀ (x₀ v v' e : Pos), ‖e‖=1 → ⟪e,v-v'⟫_ℝ=0 →
        1≤‖v-v'‖ → ‖v-v'‖≤Wmax → ‖v‖+‖v'‖≤Vmax →
        κ ≤ ⟪velocityScore f 0 (x₀,v)-velocityScore f 0 (x₀,v'),e⟫_ℝ →
        (∀ s ∈ Icc 0 T, ∀ q : Phase, ‖velocityScore f s q‖≤Cψ) →
        (∀ s ∈ Icc 0 T, ∀ x : Pos, ‖rieszField 2 f s x‖≤CE) →
        (∀ s : ℝ, ∀ q : Phase, s∈Icc 0 T → |s|<ε → ‖q-(x₀,v)‖<ε →
          ‖velocityScore f s q-velocityScore f 0 (x₀,v)‖<θ/2) →
        (∀ s : ℝ, ∀ q : Phase, s∈Icc 0 T → |s|<ε → ‖q-(x₀,v')‖<ε →
          ‖velocityScore f s q-velocityScore f 0 (x₀,v')‖<θ/2) →
        ∀ t ∈ Ioc 0 t₁, ∀ σ ∈ Icc (t/4) (3*t/4), ∀ r ∈ Ioc 0 (c₁*t),
        ∀ z z' : Phase, (Φ σ 0 z, Φ σ 0 z') ∈ tbStates x₀ v v' e δ r →
          c₀ / r ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f Φ) s z z' ∧
          (∀ s ∈ Icc 0 t, (r + |s-σ|)/4 ≤ ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
          ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖ ≤ 2*r := by
  obtain ⟨θ,cm₁,hθ0,hθ1,hcm₁0,hcm₁1,hmodel⟩ :=
    infoGram_model_uniform κ (2*Cψ) Wmax hκ (by linarith) hmax
  refine ⟨θ,hθ0,hθ1,?_⟩
  intro ε hεpos
  have hWmax0 : 0<Wmax := by linarith
  let c₀ := κ/(16*Wmax)
  have hc₀pos : 0<c₀ := by dsimp [c₀]; positivity
  -- size constants
  obtain ⟨Rv, hRv⟩ : ∃ R : ℝ, R = Vmax + 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Rv + CE := ⟨_, rfl⟩
  have hRv0 : 0 ≤ Rv := by rw [hRv]; linarith
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  -- the radius δ and the time t₁
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (θ / 4) (ε / 8) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact lt_min (by linarith) (by linarith)
  have hδθ : δ ≤ θ / 4 := by rw [hδ]; exact min_le_left _ _
  have hδε : δ ≤ ε / 8 := by rw [hδ]; exact min_le_right _ _
  have hδ1 : δ ≤ 1 / 100 := by linarith
  have hK2 : 0 < 4 * (K + 2) := by linarith
  have hCE1 : 0 < 4 * (CE + 1) := by linarith
  obtain ⟨t₁, ht₁⟩ : ∃ t : ℝ, t = min (min T 1)
      (min (ε / (4 * (K + 2))) (θ / (4 * (CE + 1)))) := ⟨_, rfl⟩
  have ht₁pos : 0 < t₁ := by
    rw [ht₁]
    exact lt_min (lt_min hT0 one_pos) (lt_min (div_pos hεpos hK2) (div_pos hθ0 hCE1))
  have ht₁T : t₁ ≤ T := by
    rw [ht₁]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have ht₁1 : t₁ ≤ 1 := by
    rw [ht₁]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have ht₁K : (K + 2) * t₁ ≤ ε / 4 := by
    have h' : t₁ ≤ ε / (4 * (K + 2)) := by
      rw [ht₁]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    rw [le_div_iff₀ hK2] at h'
    nlinarith
  have ht₁θ : 4 * (CE + 1) * t₁ ≤ θ := by
    have h' : t₁ ≤ θ / (4 * (CE + 1)) := by
      rw [ht₁]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    rw [le_div_iff₀ hCE1] at h'
    nlinarith
  -- the constant c₁
  have hpCE : 0 < 2 * Cψ * CE + 1 := by
    have := mul_nonneg (mul_nonneg two_pos.le hCψ0) hCE0
    linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = min (cm₁ / 4) (c₀ / (2 * Cψ * CE + 1)) := ⟨_, rfl⟩
  have hc₁pos : 0 < c₁ := by
    rw [hc₁]; exact lt_min (by linarith) (div_pos hc₀pos hpCE)
  have hc₁le : c₁ ≤ cm₁ / 4 := by rw [hc₁]; exact min_le_left _ _
  have hc₁le' : c₁ * (2 * Cψ * CE + 1) ≤ c₀ := by
    have h' : c₁ ≤ c₀ / (2 * Cψ * CE + 1) := by rw [hc₁]; exact min_le_right _ _
    rwa [le_div_iff₀ hpCE] at h'
  have hc₁1 : c₁ ≤ 1 := by linarith
  refine ⟨δ, t₁, c₀, c₁, hδpos, hδ1, ht₁pos, ht₁T, ht₁1, hc₀pos, hc₁pos, hc₁1, ?_⟩
  intro f Φ hΦ hΨ hField x₀ v v' e he hor hW hWmax hVmax hκe hCψ hCE hnearA hnearB
  have hS0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT0.le⟩
  intro t ht σ hσ r hr z z' hst
  obtain ⟨ht0, htt₁⟩ := ht
  obtain ⟨hσ1, hσ2⟩ := hσ
  obtain ⟨hr0, hr1⟩ := hr
  have htT : t ≤ T := le_trans htt₁ ht₁T
  have ht1 : t ≤ 1 := le_trans htt₁ ht₁1
  have hsubI : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hDer (z : Phase) (s : ℝ) (hs : s∈Icc 0 t) :
      HasDerivWithinAt (fun r=>Φ r 0 z) (vlasovField 2 f s (Φ s 0 z)) (Icc 0 t) s :=
    (hΦ z s (hsubI hs)).mono hsubI
  have hcont (z : Phase) : ContinuousOn (fun s=>Φ s 0 z) (Icc 0 t) :=
    fun s hs=>(hDer z s hs).continuousWithinAt
  have hCE' (s : ℝ) (hs : s∈Icc 0 t) := hCE s (hsubI hs)
  have hσI : σ ∈ Icc 0 t := ⟨by linarith, by linarith⟩
  have hrt : r ≤ t := by
    have : c₁ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hc₁1 ht0.le
    linarith
  have htK : K * t + 2 * t ≤ ε / 4 := by
    have e3 : K * t + 2 * t = (K + 2) * t := by ring
    rw [e3]
    exact le_trans (mul_le_mul_of_nonneg_left htt₁ (by linarith)) ht₁K
  have htθ : 4 * (CE + 1) * t ≤ θ :=
    le_trans (mul_le_mul_of_nonneg_left htt₁ (by linarith)) ht₁θ
  have htε : t < ε := by
    have : 0 ≤ K * t := mul_nonneg hK0 ht0.le
    linarith
  -- states at σ
  have hst1 : ‖Φ σ 0 z - (x₀, v)‖ ≤ δ := hst.1
  have hst2 : ‖(Φ σ 0 z').2 - v'‖ ≤ δ := hst.2.1
  obtain ⟨hs1, hs2, hsY, hs4⟩ := tb_states_bounds he hr0.le (by linarith) hst
  have hR1 : ‖(Φ σ 0 z).2‖ ≤ Rv := by
    have h' := norm_add_le ((Φ σ 0 z).2 - v) v
    have h'' : ‖(Φ σ 0 z).2‖ ≤ ‖(Φ σ 0 z).2 - v‖ + ‖v‖ := by simpa using h'
    rw [hRv]; linarith [norm_nonneg v,norm_nonneg v']
  have hR2 : ‖(Φ σ 0 z').2‖ ≤ Rv := by
    have h' := norm_add_le ((Φ σ 0 z').2 - v') v'
    have h'' : ‖(Φ σ 0 z').2‖ ≤ ‖(Φ σ 0 z').2 - v'‖ + ‖v'‖ := by simpa using h'
    rw [hRv]; linarith [norm_nonneg v,norm_nonneg v']
  -- positions stay near the starting points on [0,t]
  have hflowZ : ∀ s ∈ Icc 0 t, ‖Φ s 0 z - (x₀, v)‖ < ε := by
    intro s hs
    have h1 : ‖Φ s 0 z - Φ σ 0 z‖ ≤ K * t := by
      rw [hK]; exact dense_encounter_traj_dist_on hDer ht1 hCE0 hCE' z hRv0 hR1 hs hσI
    have e : Φ s 0 z - (x₀, v) = (Φ s 0 z - Φ σ 0 z) + (Φ σ 0 z - (x₀, v)) := by abel
    rw [e]
    have := norm_add_le (Φ s 0 z - Φ σ 0 z) (Φ σ 0 z - (x₀, v))
    linarith
  have hflowZ' : ∀ s ∈ Icc 0 t, ‖Φ s 0 z' - (x₀, v')‖ < ε := by
    intro s hs
    have h1 : ‖Φ s 0 z' - Φ σ 0 z'‖ ≤ K * t := by
      rw [hK]; exact dense_encounter_traj_dist_on hDer ht1 hCE0 hCE' z' hRv0 hR2 hs hσI
    have e : Φ s 0 z' - (x₀, v') = (Φ s 0 z' - Φ σ 0 z') + (Φ σ 0 z' - (x₀, v')) := by abel
    rw [e]
    have := norm_add_le (Φ s 0 z' - Φ σ 0 z') (Φ σ 0 z' - (x₀, v'))
    have hs4' : ‖Φ σ 0 z' - (x₀, v')‖ ≤ δ + 2 * r := hs4
    have hr2 : 2 * r ≤ 2 * t := by linarith
    linarith
  -- score closeness along the pair
  have hAclose : ∀ s ∈ Icc 0 t,
      ‖(velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z')) -
        (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'))‖ ≤ θ := by
    intro s hs
    have hsI : s ∈ Icc 0 T := hsubI hs
    have hsε : |s| < ε := by
      rw [abs_of_nonneg hs.1]; linarith [hs.2]
    have e1 := hnearA s (Φ s 0 z) hsI hsε (hflowZ s hs)
    have e2 := hnearB s (Φ s 0 z') hsI hsε (hflowZ' s hs)
    have e : (velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z')) -
        (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v')) =
        (velocityScore f s (Φ s 0 z) - velocityScore f 0 (x₀, v)) -
          (velocityScore f s (Φ s 0 z') - velocityScore f 0 (x₀, v')) := by abel
    rw [e]
    have := norm_sub_le (velocityScore f s (Φ s 0 z) - velocityScore f 0 (x₀, v))
      (velocityScore f s (Φ s 0 z') - velocityScore f 0 (x₀, v'))
    linarith
  -- the model separation, applied at τ = s - σ
  obtain ⟨Ath, hAth⟩ : ∃ g : ℝ → Pos, ∀ s,
      g s = velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z') := ⟨_, fun s => rfl⟩
  obtain ⟨Yth, hYth⟩ : ∃ g : ℝ → Pos, ∀ s, g s = (Φ s 0 z).1 - (Φ s 0 z').1 :=
    ⟨_, fun s => rfl⟩
  have hAthc : ContinuousOn Ath (Icc 0 t) := by
    have e : Ath = fun s => velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z') :=
      funext hAth
    rw [e]
    exact ((hΨ z).mono hsubI).sub ((hΨ z').mono hsubI)
  have hYthc : ContinuousOn Yth (Icc 0 t) := by
    have e : Yth = fun s => (Φ s 0 z).1 - (Φ s 0 z').1 := funext hYth
    rw [e]
    exact (continuous_fst.comp_continuousOn (hcont z)).sub
      (continuous_fst.comp_continuousOn (hcont z'))
  have hA0 : ‖velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v')‖ ≤ 2 * Cψ := by
    have h0 := norm_sub_le (velocityScore f 0 (x₀, v)) (velocityScore f 0 (x₀, v'))
    have h1 := hCψ 0 hS0 (x₀, v)
    have h2 := hCψ 0 hS0 (x₀, v')
    linarith
  have hAclose' : ∀ s ∈ Icc 0 t,
      ‖Ath s - (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'))‖ ≤ θ := by
    intro s hs
    rw [hAth]
    exact hAclose s hs
  have hYclose : ∀ s ∈ Icc 0 t,
      ‖Yth s - (r • e + (s - σ) • (v - v'))‖ ≤ θ * (r + |s - σ|) := by
    intro s hs
    have h1 := dense_encounter_model_error_on hDer hCE0 hCE' z z' v v' e hs1 hs2 hsY hs hσI
    rw [hYth, ← Real.norm_eq_abs]
    have hc1 : 2 * δ + 2 * CE * t ≤ θ := by linarith
    have h2 : δ * r ≤ θ * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
    have h3 : (2 * δ + 2 * CE * t) * ‖s - σ‖ ≤ θ * ‖s - σ‖ :=
      mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    have h4 : θ * (r + ‖s - σ‖) = θ * r + θ * ‖s - σ‖ := by ring
    linarith
  have hℓ : 0 < t / 4 := by linarith
  have hrℓ : r ≤ cm₁ * (t / 4) := by
    have h' : c₁ * t ≤ cm₁ / 4 * t := mul_le_mul_of_nonneg_right hc₁le ht0.le
    linarith
  have hℓb : t / 4 ≤ t - σ := by linarith
  have hAc : ContinuousOn (fun τ => Ath (τ + σ)) (Icc (-σ) (t - σ)) :=
    hAthc.comp (by fun_prop : Continuous (fun τ : ℝ => τ + σ)).continuousOn
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hYc : ContinuousOn (fun τ => Yth (τ + σ)) (Icc (-σ) (t - σ)) :=
    hYthc.comp (by fun_prop : Continuous (fun τ : ℝ => τ + σ)).continuousOn
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hAcl : ∀ τ ∈ Icc (-σ) (t - σ),
      ‖(fun τ => Ath (τ + σ)) τ - (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'))‖ ≤ θ :=
    fun τ hτ => hAclose' (τ + σ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hYcl : ∀ τ ∈ Icc (-σ) (t - σ),
      ‖(fun τ => Yth (τ + σ)) τ - (r • e + τ • (v - v'))‖ ≤ θ * (r + |τ|) := by
    intro τ hτ
    have h' := hYclose (τ + σ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [add_sub_cancel_right] at h'
    exact h'
  have hint := hmodel (velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'))
    e (v - v') r σ (t - σ) (t / 4) (fun τ => Ath (τ + σ)) (fun τ => Yth (τ + σ))
    he hor hW hWmax hκe hA0 hr0 hℓ hrℓ hσ1 hℓb hAc hYc hAcl hYcl
  have hint' : 2*c₀/r ≤ ∫ τ in (-σ)..(t-σ),
      ⟪Ath (τ+σ), rieszKernel 2 (Yth (τ+σ))⟫_ℝ := by
    refine (le_of_eq ?_).trans hint
    dsimp [c₀]
    field_simp [hWmax0.ne',hr0.ne']
    <;> ring
  have hsh : ∫ τ in (-σ)..(t - σ), ⟪Ath (τ + σ), rieszKernel 2 (Yth (τ + σ))⟫_ℝ =
      ∫ s in (0:ℝ)..t, ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ := by
    have h' := intervalIntegral.integral_comp_add_right
      (fun s => ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ) σ (a := -σ) (b := t - σ)
    simp only [neg_add_cancel, sub_add_cancel] at h'
    exact h'
  rw [hsh] at hint'
  have hlowS : ∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖Yth s‖ := by
    intro s hs
    have h1 := tb_Y0_lower r (s-σ) ‖v-v'‖ hr0.le hW e (v-v') he hor rfl
    have h2 := hYclose s hs
    have h3 := norm_sub_norm_le (r • e + (s-σ) • (v-v')) (Yth s)
    rw [norm_sub_rev] at h3
    have h4 : θ*(r+|s-σ|) ≤ (1/4)*(r+|s-σ|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hKc : ContinuousOn (fun s => rieszKernel 2 (Yth s)) (Icc 0 t) := by
    intro s hs
    have hne : Yth s ≠ 0 := by
      intro h0
      have h1 := hlowS s hs
      rw [h0, norm_zero] at h1
      have h2 : 0 < (r + |s - σ|) / 4 := by positivity
      linarith
    exact ContinuousAt.comp_continuousWithinAt (tb_K_continuousAt hne) (hYthc s hs)
  have hMc : ContinuousOn (fun s => ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ) (Icc 0 t) :=
    hAthc.inner hKc
  have hMi : IntervalIntegrable (fun s => ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht0.le]
    exact hMc
  have hE1i := hField z t ⟨ht0.le,htT⟩
  have hE2i := hField z' t ⟨ht0.le,htT⟩
  have hsplit : ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f Φ) s z z' =
      (∫ s in (0:ℝ)..t, ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ)
        - (∫ s in (0:ℝ)..t, ⟪velocityScore f s (Φ s 0 z), rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ)
        - ∫ s in (0:ℝ)..t, ⟪velocityScore f s (Φ s 0 z'), rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ := by
    have hcongr : EqOn (fun s => bKernel (pulledBackKernel 2 f Φ) s z z')
        (fun s => (⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ
          - ⟪velocityScore f s (Φ s 0 z), rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ)
          - ⟪velocityScore f s (Φ s 0 z'), rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ)
        (uIcc 0 t) := by
      intro s _
      dsimp only
      rw [tb_bKernel_eq, hAth, hYth]
    rw [intervalIntegral.integral_congr hcongr]
    rw [intervalIntegral.integral_sub (hMi.sub hE1i) hE2i,
      intervalIntegral.integral_sub hMi hE1i]
  -- bounds on the field terms
  have hFieldBound (s : ℝ) (hs : s∈Icc 0 T) (q : Phase) :
      ‖⟪velocityScore f s q,rieszField 2 f s q.1⟫_ℝ‖ ≤ Cψ*CE := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hCψ s hs q) (hCE s hs q.1) (norm_nonneg _) hCψ0)
  have hI1 : ‖∫ s in (0:ℝ)..t,
      ⟪velocityScore f s (Φ s 0 z), rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ‖ ≤ Cψ * CE * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs =>
      hFieldBound s (hsubI (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht0.le] at hs)))
        (Φ s 0 z))
  have hI2 : ‖∫ s in (0:ℝ)..t,
      ⟪velocityScore f s (Φ s 0 z'), rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ‖ ≤ Cψ * CE * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs =>
      hFieldBound s (hsubI (Ioc_subset_Icc_self (by rwa [uIoc_of_le ht0.le] at hs)))
        (Φ s 0 z'))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht0] at hI1 hI2
  have hI1' := abs_le.mp hI1
  have hI2' := abs_le.mp hI2
  -- the coupling constant: 2 Cψ CE t ≤ c₀ / r
  have hcorr : 2 * Cψ * CE * t ≤ c₀ / r := by
    rw [le_div_iff₀ hr0]
    have hC2 : 0 ≤ 2 * Cψ * CE := by
      have := mul_nonneg two_pos.le hCψ0
      exact mul_nonneg this hCE0
    have k1 : 2 * Cψ * CE * t * r ≤ 2 * Cψ * CE * t * (c₁ * t) :=
      mul_le_mul_of_nonneg_left hr1 (mul_nonneg hC2 ht0.le)
    have k2 : t * t ≤ 1 := by
      have := mul_le_mul ht1 ht1 ht0.le zero_le_one
      linarith
    have k3 : 2 * Cψ * CE * t * (c₁ * t) ≤ 2 * Cψ * CE * c₁ := by
      have e6 : 2 * Cψ * CE * t * (c₁ * t) = (2 * Cψ * CE * c₁) * (t * t) := by ring
      rw [e6]
      exact mul_le_of_le_one_right (mul_nonneg hC2 hc₁pos.le) k2
    have k4 : 2 * Cψ * CE * c₁ ≤ c₁ * (2 * Cψ * CE + 1) := by linarith [hc₁pos]
    linarith
  have hM2 : 2 * (c₀ / r) ≤ ∫ s in (0:ℝ)..t, ⟪Ath s, rieszKernel 2 (Yth s)⟫_ℝ := by
    have e5 : 2 * c₀ / r = 2 * (c₀ / r) := by ring
    rw [← e5]
    exact hint'
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit]
    linarith [hI1'.1, hI1'.2, hI2'.1, hI2'.2, hcorr, hM2]
  · intro s hs
    have h1 := hlowS s hs
    rw [hYth] at h1
    exact h1
  · have H := hYclose σ hσI
    rw [sub_self,abs_zero,zero_smul,add_zero] at H
    have H' := norm_add_le (Yth σ - r • e) (r • e)
    rw [sub_add_cancel,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos hr0] at H'
    rw [← hYth]
    have hc : θ*r ≤ r := mul_le_of_le_one_left hr0.le (by linarith)
    linarith


set_option maxHeartbeats 550000 in
theorem dense_uniform_encounter_core (T κ Cψ CE Wmax Vmax : ℝ)
    (hT0 : 0<T) (hκ : 0<κ) (hCψ0 : 0≤Cψ) (hCE0 : 0≤CE)
    (hmax : 1≤Wmax) (hVmax₀ : 0≤Vmax) :
    ∃ θ : ℝ, 0<θ ∧ θ<1/100 ∧ ∀ ε : ℝ, 0<ε →
    ∃ δ t₁ c₀ c₁ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧ 0 < t₁ ∧ t₁ ≤ T ∧ t₁ ≤ 1 ∧
      0 < c₀ ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
        IsVlasovFrame 2 T f Φ → PathLossProfile T f →
        ∀ (x₀ v v' e : Pos), ‖e‖=1 → ⟪e,v-v'⟫_ℝ=0 →
        1≤‖v-v'‖ → ‖v-v'‖≤Wmax → ‖v‖+‖v'‖≤Vmax →
        κ ≤ ⟪velocityScore f 0 (x₀,v)-velocityScore f 0 (x₀,v'),e⟫_ℝ →
        (∀ s ∈ profileTimeInterval T, ∀ q : Phase, ‖velocityScore f s q‖≤Cψ) →
        (∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖≤CE) →
        (∀ s : ℝ, ∀ q : Phase, s∈profileTimeInterval T → |s|<ε → ‖q-(x₀,v)‖<ε →
          ‖velocityScore f s q-velocityScore f 0 (x₀,v)‖<θ/2) →
        (∀ s : ℝ, ∀ q : Phase, s∈profileTimeInterval T → |s|<ε → ‖q-(x₀,v')‖<ε →
          ‖velocityScore f s q-velocityScore f 0 (x₀,v')‖<θ/2) →
        ∀ t ∈ Ioc 0 t₁, ∀ σ ∈ Icc (t/4) (3*t/4), ∀ r ∈ Ioc 0 (c₁*t),
        ∀ z z' : Phase, (Φ σ 0 z, Φ σ 0 z') ∈ tbStates x₀ v v' e δ r →
          c₀ / r ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f Φ) s z z' ∧
          (∀ s ∈ Icc 0 t, (r + |s-σ|)/4 ≤ ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
          ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖ ≤ 2*r := by
  obtain ⟨θ,hθ,hθmax,H⟩ := dense_uniform_encounter_core_on T κ Cψ CE Wmax Vmax
    hT0 hκ hCψ0 hCE0 hmax hVmax₀
  refine ⟨θ,hθ,hθmax,?_⟩
  intro ε hε
  obtain ⟨δ,t₁,c₀,c₁,hδ,hδmax,ht₁,ht₁T,ht₁max,hc₀,hc₁,hc₁max,H'⟩ := H ε hε
  refine ⟨δ,t₁,c₀,c₁,hδ,hδmax,ht₁,ht₁T,ht₁max,hc₀,hc₁,hc₁max,?_⟩
  intro f Φ hΦ hf x₀ v v' e he hor hW hWmax hv hgain hCψ hCE hA hB
  have hsub : Icc (0:ℝ) T ⊆ profileTimeInterval T := fun _ h=>⟨h.1,by linarith [h.2]⟩
  have hField (z : Phase) (t : ℝ) (ht : t∈Icc 0 T) :=
    tb_E_integrable hΦ hf ht.2 ht.1 hCψ hCE z
  exact H' f Φ (fun z s hs=>tb_flow_deriv hΦ hf le_rfl z s hs)
    (fun z=>tb_score_path_continuousOn hΦ hf le_rfl z) hField x₀ v v' e he hor hW hWmax hv hgain
    (fun s hs=>hCψ s (hsub hs)) (fun s hs=>hCE s (hsub hs))
    (fun s z hs=>hA s z (hsub hs)) (fun s z hs=>hB s z (hsub hs))

end RieszChaos.ProofsB
