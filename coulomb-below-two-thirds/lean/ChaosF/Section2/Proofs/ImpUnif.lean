module

public import ChaosF.Section2.Proofs.ImpParam

/-! # Part F, Section 2: uniform constants for the impulse bounds (file ImpUnif)

Helper prefix `iu_`.  `ip_uniform` is `ip_final` with the constants chosen before the marks `f`, the flow `φ`,
the cut-off `ε`, the set `S` and the step: the two-time constants `B, u₀` come from `RepulsiveChaos.two_time_mass`
for the fixed `T pad Cf cf`, and the row bound `iu_row_sq` has the explicit constant `2 (1 + 18432 B)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The row second moment of `ie_row_sq`, with the explicit constant `2 (1 + 18432 B)`. -/
theorem iu_row_sq {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3))) :
    ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
      ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad →
      c < e → e - c ≤ u₀ → e - c ≤ 1 → d ≤ e - c → ∀ z : Phase,
      ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
        2 * (1 + 18432 * B) * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := by
  intro ε d q hε hd hd1 hq a c e ha hc he hce hl hl1 hdl z
  obtain ⟨K, hK1, hK2, hK3⟩ := ie_K_exists hd hd1
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  haveI : IsFiniteMeasure (volume.restrict (Ioc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hce' : c ≤ e := hce.le
  have hAm : Measurable (fun p : ℝ × Phase => iq_Ac K φ a c e z p.2 p.1) :=
    iq_Ac_meas (K := K) hφ ha hc he hce' z
  have hAM : ∀ (u : ℝ) (z' : Phase), iq_Ac K φ a c e z z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) :=
    fun u z' => iq_Ac_le K φ a c e z z' u
  have hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ iq_Ac K φ a c e z z' u :=
    fun u z' => iq_Ac_nonneg K φ a c e z z' u
  have hL0 : 0 < e - c := by linarith
  -- the Fubini step: `∫ Y² dμ ≤ ∫∫ Gb`
  have hGi := ic_Gb_int (c := c) (e := e) hd (k1 := 256 * B * (K : ℝ) ^ 2 / d) (k2 := 16 * B * (K : ℝ) ^ 2)
    (by positivity) (by positivity)
  have hYsq := iq_sq_fubini (RepulsiveChaos.markLaw f a) (Ioc c e) (fun u z' => iq_Ac K φ a c e z z' u)
    (fun u z' => hA0 u z') (fun u z' => hAM u z') hAm
    (fun p : ℝ × ℝ => (if |p.1 - p.2| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
      16 * B * (K : ℝ) ^ 2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)) hGi
    (iq_G_ae hf hφ hB H2 ha hc he hd hK2 hl z)
  have hprod := ic_prod_bound (c := c) (e := e) hd hdl (k1 := 256 * B * (K : ℝ) ^ 2 / d)
    (k2 := 16 * B * (K : ℝ) ^ 2) (by positivity) (by positivity)
  have hlog : Real.log ((e - c) / d) ≤ |Real.log d| := by
    rw [Real.log_div hL0.ne' hd.ne']
    have h1 : Real.log (e - c) ≤ 0 := Real.log_nonpos hL0.le hl1
    have h2 : -Real.log d ≤ |Real.log d| := neg_le_abs _
    linarith
  have hS := (hprod.trans (iq_S_bound hB (Nat.cast_nonneg K) hd hL0 hlog))
  have hUI : ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2)
        ∂(RepulsiveChaos.markLaw f a) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z' => by positivity)
      ((integrable_const _).add ((iq_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _))
      (ae_of_all _ fun z' => ?_)
    exact iq_sq_ineq (norm_nonneg _) (iq_UI_le hχ hζ hε hd hK1 hq hce' hAm hAM hA0 z')
  have hsplit : ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2)
      ∂(RepulsiveChaos.markLaw f a) =
      2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := by
    rw [integral_add (integrable_const _)
      ((iq_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _), integral_const,
      integral_const_mul]
    simp
  have key := iq_arith hB (Nat.cast_nonneg K) hK3 (abs_nonneg _) hL0 hl1 hq
    (S := ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a))
    (hYsq.trans hS)
  calc ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a)
      ≤ _ := hUI
    _ = 2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := hsplit
    _ ≤ 2 * (1 + 18432 * B) * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := key
/-- **Uniform impulse bounds** (`ip_uniform`, the form of `ip_final` for `exterior_impulse`): the constants `Λr Λs N₀`
depend only on `T pad Cf cf`, the cut-off `χ ζ`, the exponents and `A, Kg`; they are chosen before the marks `f`, the flow
`φ`, the core radius `ε`, the symmetric set `S` and the step `[c, e]`. -/
theorem ip_uniform {T pad Cf cf : ℝ} (hCf : 0 < Cf) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {θ δd δh : ℝ} (hexp : ExteriorExponents θ δd δh)
    {A : ℝ} (hA1 : 1 ≤ A) (hA6 : 6 ^ θ / θ ≤ A)
    {Kg : ℝ} (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg) :
    ∃ Λr Λs : ℝ, ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
      (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (ε : ℝ) (hε : 0 < ε)
      (S : Set (Phase × Phase)) (hS : MeasurableSet S) (hsym : ∀ p : Phase × Phase, p ∈ S ↔ p.swap ∈ S)
      (N : ℕ), N₀ ≤ N → ∀ {a c e : ℝ},
      a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad → c < e →
      e - c ≤ (N : ℝ) ^ (-δh) → ∀ Sf : Finset (Fin N), ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
        Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ
          ≤ ENNReal.ofReal (8 * Real.exp (-(A * (N : ℝ) ^ θ))) ∧
        ∀ Z ∈ G,
          (∀ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
              (ic_W χ ζ ε ((N : ℝ) ^ (-δd)) ((N : ℝ)⁻¹) φ a c e S) (Z i) (Z k)‖ ≤
              Λr * ((N : ℝ) ^ θ * (N : ℝ)⁻¹ * (e - c) / ((N : ℝ) ^ (-δd)) ^ 2)) ∧
          ∑ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
              (ic_W χ ζ ε ((N : ℝ) ^ (-δd)) ((N : ℝ)⁻¹) φ a c e S) (Z i) (Z k)‖ ^ 2 ≤
              Λs * min ((e - c) ^ 2 / (N : ℝ) ^ (-δd))
                ((e - c) * (1 + |Real.log ((N : ℝ) ^ (-δd))|) ^ 3) := by
  have hθ : 0 < θ := hexp.theta_pos
  have hδd : 0 < δd := by linarith [hexp.d_le]
  have hδh : 0 < δh := hexp.h_pos
  have hθ1 : θ ≤ 1 := by linarith [hexp.pp]
  have hA0 : 0 < A := by linarith
  obtain ⟨B, u₀, hB0, hu0, hTM⟩ := RepulsiveChaos.two_time_mass T pad Cf cf
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = 2 * (1 + 18432 * B) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; positivity
  obtain ⟨Ce, hCe0, hCe⟩ := ip_exp_decay hθ hA0 hδd.le
  have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf.le
  have hbv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 :=
    ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by
    rw [hκdef]
    have := mul_nonneg hρ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hbv)
    linarith
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = 12 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol :=
    ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by
    rw [hK1def]
    exact mul_nonneg (mul_nonneg (by norm_num) hρ) hbv
  obtain ⟨Kv, hKvdef⟩ : ∃ Kv : ℝ, Kv = max K1 Cs := ⟨_, rfl⟩
  have hKv : 0 ≤ Kv := by rw [hKvdef]; exact le_max_of_le_left hK1
  obtain ⟨Kc, hKcdef⟩ : ∃ Kc : ℝ, Kc = Kv + 1 := ⟨_, rfl⟩
  have hKc : 0 ≤ Kc := by rw [hKcdef]; linarith
  have hT : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-δh)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδh).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (hT.eventually (gt_mem_nhds (lt_min hu0 one_pos)))
  refine ⟨5 * (Real.sqrt (4 * Kc * A) + 32 * A),
    16 * (3 * ((8 * Kc + 4 * κ * Real.sqrt Kc * Kg * (2 * A + 1) + 16 * κ ^ 2 * Kg * A
      + 4 * κ * Real.sqrt Kc * Kg * (8 * A ^ 3 + 1) + 512 * κ * A ^ 2 * Kg)
      + 2 * A * (5 * (Real.sqrt (4 * Kc * A) + 32 * A)) ^ 2) + 3072 * Ce),
    max N₁ 2, ?_⟩
  intro f hf φ hφ ε hε S hS hsym N hN a c e ha hc he hce hlh Sf
  have H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)) :=
    fun t s w y r ht hs hst hsu hy hr => hTM f hf.toRepulsive φ hφ
      (fun t ht s hs => im_map hf hφ hs ht) t ht s hs hst hsu w y r hy hr
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNh := hN₁ N hN1'
  have hNh' : (N : ℝ) ^ (-δh) ≤ u₀ ∧ (N : ℝ) ^ (-δh) ≤ 1 := by
    rw [lt_min_iff] at hNh
    exact ⟨hNh.1.le, hNh.2.le⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hl0 : 0 < e - c := sub_pos.2 hce
  have hl_u : e - c ≤ u₀ := le_trans hlh hNh'.1
  have hl_1 : e - c ≤ 1 := le_trans hlh hNh'.2
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (N : ℝ) ^ θ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (N : ℝ) ^ (-δd) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (N : ℝ) ^ (-δh) := ⟨_, rfl⟩
  rw [← hp, ← hq, ← hd]
  have hNq : (N : ℝ) * q = 1 := by rw [hq]; exact mul_inv_cancel₀ hN0.ne'
  have hq0 : 0 < q := by rw [hq]; exact inv_pos.2 hN0
  have hq1 : q ≤ 1 := by rw [hq]; exact inv_le_one_of_one_le₀ hN1
  have hp1 : 1 ≤ p := by rw [hp]; exact Real.one_le_rpow hN1 hθ.le
  have hp0 : 0 ≤ p := by linarith
  have hd0 : 0 < d := by rw [hd]; exact Real.rpow_pos_of_pos hN0 _
  have hd1 : d ≤ 1 := by rw [hd]; exact ip_rpow_le_one hN1 (by linarith)
  have hl1 : e - c ≤ 1 := hl_1
  have hmon := ip_monomials hexp hN1
  have f1 : p * d ≤ 1 := by rw [hp, hd]; exact hmon.1
  have f2 : p * h ≤ 1 := by rw [hp, hh]; exact hmon.2.1
  have f3 : p ^ 2 * q ≤ 1 := by
    rw [hp, hq, ← Real.rpow_neg_one]; exact hmon.2.2.2.1
  have f4 : d ^ 3 ≤ p * q := by
    rw [hd, hp, hq, ← Real.rpow_neg_one]; exact hmon.2.2.2.2.1
  have f5 : p ^ 3 * q ^ 2 ≤ d ^ 3 := by
    rw [hp, hq, hd, ← Real.rpow_neg_one]; exact hmon.2.2.2.2.2.1
  have f6 : p ^ 3 * q ^ 2 * h ≤ d ^ 4 := by
    rw [hp, hq, hh, hd, ← Real.rpow_neg_one]; exact hmon.2.2.2.2.2.2
  have f7 : p ^ 2 * q ≤ d := by
    rw [hp, hq, hd, ← Real.rpow_neg_one, ip_pow_mul_rpow hN0]
    exact ip_rpow_le hN1 (by push_cast; linarith [hexp.row, hexp.d_le])
  have f8 : p ^ 2 * q * h ≤ d ^ 2 := by
    rw [hp, hq, hh, hd, ← Real.rpow_neg_one, ip_pow_mul_rpow hN0, ← Real.rpow_add hN0,
      ip_npow hN0.le]
    exact ip_rpow_le hN1 (by push_cast; linarith [hexp.row, hexp.ph])
  have hpq : p * q ≤ 1 := by
    rw [hp, hq, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
    exact ip_rpow_le_one hN1 (by linarith)
  have hp2q : p ^ 2 * q ≤ 1 := f3
  have hlh' : e - c ≤ h := by rw [hh]; exact hlh
  have hLr : 1 ≤ (1 + |Real.log d|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg (Real.log d)])
  obtain ⟨Fpl, FVd, FA, FC, Fl2⟩ := ip_facts hp1 hd0 hd1 hl0 hl1 hlh' hq0 hLr f1
    f2 f5 f6 f7 f8
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = min ((e - c) ^ 2 / d) ((e - c) * (1 + |Real.log d|) ^ 3) :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt (le_min (div_nonneg (sq_nonneg _) hd0.le)
      (mul_nonneg hl0.le (pow_nonneg (by positivity) 3)))⟩
  rw [← hs2] at Fpl FVd FA FC Fl2
  have hK1le : K1 ≤ Kv := by rw [hKvdef]; exact le_max_left _ _
  have hCsle : Cs ≤ Kv := by rw [hKvdef]; exact le_max_right _ _
  have hX0 : 0 ≤ (e - c) ^ 2 / d := div_nonneg (sq_nonneg _) hd0.le
  have hY0 : 0 ≤ (e - c) * (1 + |Real.log d|) ^ 3 := mul_nonneg hl0.le (pow_nonneg (by positivity) 3)
  have hV0 : 0 ≤ Kv * q ^ 2 * s ^ 2 := mul_nonneg (mul_nonneg hKv (sq_nonneg q)) (sq_nonneg s)
  have hVb : ∀ z : Phase, ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a)
      ≤ Kv * q ^ 2 * s ^ 2 := by
    intro z
    rw [hs2]
    have hL2 := im_row_L2 hχ hζ hf hφ ha hc he hε hd0 hq0.le z
    rw [abs_of_pos hl0, inv_div] at hL2
    have eK : q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (4 / d))) * (e - c) ^ 2
        = q ^ 2 * K1 * ((e - c) ^ 2 / d) := by
      rw [hK1def]; ring
    have hXb := le_trans hL2 (le_of_eq eK)
    by_cases hdl : d ≤ e - c
    · have hIE := iu_row_sq hχ hζ hf hφ hB0.le H2 hε hd0 hd1 hq0.le ha hc he hce hl_u hl_1 hdl z
      rw [← hCsdef] at hIE
      have eY : Cs * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3
          = q ^ 2 * Cs * ((e - c) * (1 + |Real.log d|) ^ 3) := by ring
      rw [eY] at hIE
      rcases le_total ((e - c) ^ 2 / d) ((e - c) * (1 + |Real.log d|) ^ 3) with hXY | hXY
      · rw [min_eq_left hXY]
        calc _ ≤ q ^ 2 * K1 * ((e - c) ^ 2 / d) := hXb
          _ ≤ q ^ 2 * Kv * ((e - c) ^ 2 / d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1le (sq_nonneg q)) hX0
          _ = Kv * q ^ 2 * ((e - c) ^ 2 / d) := by ring
      · rw [min_eq_right hXY]
        calc _ ≤ q ^ 2 * Cs * ((e - c) * (1 + |Real.log d|) ^ 3) := hIE
          _ ≤ q ^ 2 * Kv * ((e - c) * (1 + |Real.log d|) ^ 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCsle (sq_nonneg q)) hY0
          _ = Kv * q ^ 2 * ((e - c) * (1 + |Real.log d|) ^ 3) := by ring
    · push_neg at hdl
      have hXY : (e - c) ^ 2 / d ≤ (e - c) * (1 + |Real.log d|) ^ 3 := by
        have h1 : (e - c) ^ 2 / d ≤ e - c := by
          rw [div_le_iff₀ hd0]
          calc (e - c) ^ 2 = (e - c) * (e - c) := sq _
            _ ≤ (e - c) * d := mul_le_mul_of_nonneg_left hdl.le hl0.le
        have h2 : e - c ≤ (e - c) * (1 + |Real.log d|) ^ 3 := le_mul_of_one_le_right hl0.le hLr
        exact le_trans h1 h2
      rw [min_eq_left hXY]
      calc _ ≤ q ^ 2 * K1 * ((e - c) ^ 2 / d) := hXb
        _ ≤ q ^ 2 * Kv * ((e - c) ^ 2 / d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1le (sq_nonneg q)) hX0
        _ = Kv * q ^ 2 * ((e - c) ^ 2 / d) := by ring
  have hQ : 1 ≤ A * p := le_trans hA1 (le_mul_of_one_le_right hA0.le hp1)
  have hlog : Real.log (6 * (N : ℝ)) ≤ A * p := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 6 * (N : ℝ)) hθ
    rw [Real.mul_rpow (by norm_num) hN0.le] at h1
    rw [hp]
    calc Real.log (6 * (N : ℝ)) ≤ (6 : ℝ) ^ θ * (N : ℝ) ^ θ / θ := h1
      _ = (6 ^ θ / θ) * (N : ℝ) ^ θ := by ring
      _ ≤ A * (N : ℝ) ^ θ := mul_le_mul_of_nonneg_right hA6 (Real.rpow_nonneg hN0.le _)
  obtain ⟨G, hGm, hGmass, hGgood⟩ := ii_instance_gen hf hφ hχ hζ hε hd0 hq0 ha hc he hce hS hsym
    hV0 hVb hN2 Sf hQ hlog Kg hKg hKP
  simp only [abs_of_pos hl0] at hGgood
  refine ⟨G, hGm, hGmass, fun Z hZ => ?_⟩
  obtain ⟨hrow, hsq⟩ := hGgood Z hZ
  have hp0' : 0 < p := by linarith
  have hWb : ii_W (Kv * q ^ 2 * s ^ 2) q (e - c) ≤ Kc * q ^ 2 * s ^ 2 := by
    unfold ii_W
    have := mul_le_mul_of_nonneg_left Fl2 (sq_nonneg q)
    rw [hKcdef]
    linarith
  have hvb : 4 * ii_W (Kv * q ^ 2 * s ^ 2) q (e - c) ≤ 4 * Kc * q ^ 2 * s ^ 2 := by
    have := hWb
    linarith
  have hB : 2 * ii_Bq q d (e - c) = 2 * (16 * q / d ^ 2 * (e - c)) := by unfold ii_Bq; ring
  have hB0' : 0 ≤ 2 * ii_Bq q d (e - c) := by
    rw [hB]
    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hq0.le)
      (sq_nonneg d)) hl0.le)
  have hM : 2 * ii_Mq Cf cf q (e - c) = 2 * (q * κ * (e - c)) := by
    rw [hκdef]; unfold ii_Mq; ring
  have hs0' : 0 ≤ s := hs0
  refine ⟨fun i => (hrow i).trans ?_, ?_⟩
  · exact ip_row_real hNq hN0.le hq0 hp0' hA0 hd0 hl0 hKc f4 FVd hvb hB
  · have hX := ip_xs_real hN0 hNq hq0 hq1 hp1 hpq hp2q hl0 hs0' hA0 hKc hκ hKg Fpl FA hM hvb hB
    have hY := ip_rowsq_real hNq hN0.le hq0 hp0' hA0 hd0 hl0 hKc f4 FVd hvb hB hB0' FC
    have hE : Real.exp (-(A * p)) * (N : ℝ) / d ^ 4 ≤ Ce := by
      rw [hp, hd]; exact hCe _ hN1
    have hZ := ip_exp_term hNq hB hE hCe0 Fl2
    calc _ ≤ _ := hsq
      _ ≤ 16 * (3 * ((8 * Kc + 4 * κ * Real.sqrt Kc * Kg * (2 * A + 1) + 16 * κ ^ 2 * Kg * A
            + 4 * κ * Real.sqrt Kc * Kg * (8 * A ^ 3 + 1) + 512 * κ * A ^ 2 * Kg) * s ^ 2
            + 2 * A * (5 * (Real.sqrt (4 * Kc * A) + 32 * A)) ^ 2 * s ^ 2) + 3072 * Ce * s ^ 2) := by
          linarith [hX, hY, hZ]
      _ = 16 * (3 * ((8 * Kc + 4 * κ * Real.sqrt Kc * Kg * (2 * A + 1) + 16 * κ ^ 2 * Kg * A
            + 4 * κ * Real.sqrt Kc * Kg * (8 * A ^ 3 + 1) + 512 * κ * A ^ 2 * Kg)
            + 2 * A * (5 * (Real.sqrt (4 * Kc * A) + 32 * A)) ^ 2) + 3072 * Ce)
          * min ((e - c) ^ 2 / d) ((e - c) * (1 + |Real.log d|) ^ 3) := by
          rw [← hs2]; ring

end ChaosF.Proofs
