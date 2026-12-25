module

public import ChaosF.Section7.Proofs.MkrMat3
public import ChaosF.Section6.Proofs.CoarseHitOccupation
public import ChaosF.Section6.Proofs.CoarseOccupation

/-! # Marker matchings, mean of the window kernels (J4-IV, part A)

`mkrKern_mean_proof`: the window kernel `mkrKern F N s (Icc c d) r` has mean `≲ L⁴ (r³ + r² (d-c))`
under the coarse marginal `hatLaw`. Proof: a visit `t₀ ∈ [c,d]` within `r` gives (re-launching the
flow at `t₀`) a time set of length `≥ min(τ'/2, r/(2V))` within `2r` on the window
`W = [c, c + τ']`, `τ' = (d-c)+r`; the occupation mean on `W` and Markov's inequality conclude. -/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- The clipped time parametrisation: the occupation set of the window is measurable in the
second point, for fixed base point `z`. -/
theorem mkr_vol_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) (a e : ℝ) (hae : a ≤ e)
    (hI : Icc a e ⊆ paddedWindow T pad) (z : Phase) (r : ℝ) :
    Measurable (fun z' : Phase => volume {t ∈ Icc a e | ‖(φ t s z).1 - (φ t s z').1‖ ≤ r}) := by
  let k : ℝ → ℝ := fun t => max a (min e t)
  have hk : Continuous k := by unfold k; fun_prop
  have hki : ∀ t ∈ Icc a e, k t = t := fun t ht => by
    unfold k; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hkI : ∀ t, k t ∈ Icc a e := fun t => ⟨le_max_left _ _, max_le hae (min_le_left _ _)⟩
  have hc : Continuous (fun p : Phase × ℝ => φ (k p.2) s p.1) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk
      (continuous_const.prodMk continuous_fst)).continuousOn ?_
    intro p _
    exact ⟨hI (hkI p.2), hs, mem_univ _⟩
  have h0 : Continuous (fun p : Phase × ℝ => φ (k p.2) s z) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk
      (continuous_const.prodMk continuous_const)).continuousOn ?_
    intro p _
    exact ⟨hI (hkI p.2), hs, mem_univ _⟩
  let V : Phase → Set ℝ := fun z' => {t ∈ Icc a e | ‖(φ t s z).1 - (φ t s z').1‖ ≤ r}
  have hV : MeasurableSet {p : Phase × ℝ | p.2 ∈ V p.1} := by
    have he : {p : Phase × ℝ | p.2 ∈ V p.1} =
        Prod.snd ⁻¹' Icc a e ∩ {p | ‖(φ (k p.2) s z).1 - (φ (k p.2) s p.1).1‖ ≤ r} := by
      ext p
      constructor
      · rintro ⟨ht, hx⟩
        refine ⟨ht, ?_⟩
        change ‖(φ (k p.2) s z).1 - (φ (k p.2) s p.1).1‖ ≤ r
        rw [hki p.2 ht]
        exact hx
      · rintro ⟨ht, hx⟩
        refine ⟨ht, ?_⟩
        change ‖(φ (k p.2) s z).1 - (φ (k p.2) s p.1).1‖ ≤ r at hx
        change ‖(φ p.2 s z).1 - (φ p.2 s p.1).1‖ ≤ r
        rwa [hki p.2 ht] at hx
    rw [he]
    exact (measurable_snd measurableSet_Icc).inter
      (measurableSet_le (h0.measurable.fst.sub hc.measurable.fst).norm measurable_const)
  have he : (fun z' : Phase => volume (V z')) =
      fun z' => ∫⁻ t, ({q : Phase × ℝ | q.2 ∈ V q.1}).indicator (1 : Phase × ℝ → ℝ≥0∞) (z', t) := by
    funext z'
    have hm : MeasurableSet (V z') := (measurable_const.prodMk measurable_id) hV
    rw [← lintegral_indicator_one hm]
    apply lintegral_congr
    intro t
    by_cases hh : t ∈ V z' <;> simp [hh]
  change Measurable (fun z' => volume (V z'))
  rw [he]
  exact (measurable_const.indicator hV).lintegral_prod_right'

/-- Markov's inequality for the occupation length (a copy of the private `encounter_markov`). -/
theorem mkr_encounter_markov {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ≥0∞) (hg : Measurable g) (τ r V M : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hV : 0 < V) (hM : 0 ≤ M) (hmean : ∫⁻ z, g z ∂μ ≤ ENNReal.ofReal (M*τ*(2*r)^3)) :
    μ {z | ENNReal.ofReal (min (τ/2) (r/(2*V))) ≤ g z} ≤
      ENNReal.ofReal (16*M*(r^3+τ*r^2*V)) := by
  let δ := min (τ/2) (r/(2*V))
  have hδ : 0 < δ := lt_min (half_pos hτ) (by positivity)
  refine (meas_ge_le_lintegral_div hg.aemeasurable (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    ENNReal.ofReal_ne_top).trans ?_
  calc
    _ ≤ ENNReal.ofReal (M*τ*(2*r)^3) / ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal (M*τ*(2*r)^3/δ) := (ENNReal.ofReal_div_of_pos hδ).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold δ
      by_cases hh : τ/2 ≤ r/(2*V)
      · rw [min_eq_left hh]
        have he : M*τ*(2*r)^3/(τ/2)=16*M*r^3 := by field_simp <;> ring
        rw [he]
        nlinarith [mul_nonneg hM (show 0 ≤ τ*r^2*V by positivity)]
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hh))]
        have he : M*τ*(2*r)^3/(r/(2*V)) = 16*M*τ*r^2*V := by field_simp <;> ring
        rw [he]
        nlinarith [mul_nonneg hM (pow_nonneg hr.le 3)]

/-- The arithmetic of the final bound. -/
theorem mkr_kern_arith (L r D τ' V M K₁ K₂ : ℝ) (hL : 1 ≤ L) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hτ' : τ' = D + r) (hM : 0 ≤ M) (hMK : M ≤ K₁) (hK₂ : 0 ≤ K₂) (hV0 : 0 ≤ V)
    (hVb : V ≤ K₂ * L ^ 2) :
    16 * M * (r ^ 3 + τ' * r ^ 2 * V) ≤ 16 * K₁ * (1 + K₂) * (L ^ 4 * (r ^ 3 + r ^ 2 * D)) := by
  have hX : τ' * r ^ 2 = r ^ 3 + r ^ 2 * D := by rw [hτ']; ring
  have hτ0 : 0 ≤ τ' := by rw [hτ']; linarith
  have hX0 : 0 ≤ r ^ 3 + r ^ 2 * D := by positivity
  have hL4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hL40 : 1 ≤ L ^ 4 := by nlinarith
  have hr3 : r ^ 3 ≤ r ^ 3 + r ^ 2 * D := by nlinarith [sq_nonneg r]
  have hpos : 0 ≤ r ^ 3 + τ' * r ^ 2 * V := by
    have : 0 ≤ τ' * r ^ 2 * V := mul_nonneg (mul_nonneg hτ0 (sq_nonneg r)) hV0
    have : 0 ≤ r ^ 3 := pow_nonneg hr 3
    linarith
  have h1 : τ' * r ^ 2 * V ≤ (r ^ 3 + r ^ 2 * D) * (K₂ * L ^ 4) := by
    rw [hX]
    calc (r ^ 3 + r ^ 2 * D) * V ≤ (r ^ 3 + r ^ 2 * D) * (K₂ * L ^ 2) :=
          mul_le_mul_of_nonneg_left hVb hX0
      _ ≤ (r ^ 3 + r ^ 2 * D) * (K₂ * L ^ 4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hL4 hK₂) hX0
  have h2 : r ^ 3 + τ' * r ^ 2 * V ≤ (r ^ 3 + r ^ 2 * D) * (1 + K₂) * L ^ 4 := by
    have hXL : r ^ 3 + r ^ 2 * D ≤ (r ^ 3 + r ^ 2 * D) * L ^ 4 := le_mul_of_one_le_right hX0 hL40
    nlinarith [h1, hXL, hr3]
  have h3 : M * (r ^ 3 + τ' * r ^ 2 * V) ≤ K₁ * ((r ^ 3 + r ^ 2 * D) * (1 + K₂) * L ^ 4) :=
    calc M * (r ^ 3 + τ' * r ^ 2 * V) ≤ K₁ * (r ^ 3 + τ' * r ^ 2 * V) :=
          mul_le_mul_of_nonneg_right hMK hpos
      _ ≤ K₁ * ((r ^ 3 + r ^ 2 * D) * (1 + K₂) * L ^ 4) := mul_le_mul_of_nonneg_left h2 (le_trans hM hMK)
  nlinarith [h3]

/-- **Mean of the window kernels** (J4-IV, A): on an interval window `Icc c d ⊆ [α, θ]`, the mean of
`mkrKern` under the coarse marginal is `≲ L⁴ (r³ + r² (d-c))`. -/
theorem mkrKern_mean_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N →
      ∀ μ : Measure Phase, μ = F.hatLaw N s →
      ∀ (c d r : ℝ), c ≤ d → Icc c d ⊆ Icc F.α F.θ → 0 < r → ∀ z : Phase,
        ∫⁻ z', ENNReal.ofReal (mkrKern F N s (Icc c d) r z z') ∂μ ≤
          ENNReal.ofReal (C * logScale N ^ 4 * (r ^ 3 + r ^ 2 * (d - c))) := by
  obtain ⟨Cl, hCl, Nl, hl⟩ := coarse_laws P hP Bs T pad Cf cf
  by_cases hp : 0 < pad
  swap
  · refine ⟨1, one_pos, 0, ?_⟩
    intro F N s _ hF
    exact absurd hF.env.data.pad_pos hp
  obtain ⟨Ns, hNs⟩ := coarse_large_scales pad Cf hp
  have hK1 : 0 ≤ 1 + Cl := by linarith
  obtain ⟨K₂, hK₂def⟩ : ∃ K₂ : ℝ, K₂ = 1 + |Cf| + |Cf| * (1 + pad / 2) := ⟨_, rfl⟩
  have hK₂ : 0 ≤ K₂ := by
    rw [hK₂def]; have := abs_nonneg Cf; have : 0 ≤ pad := hp.le; nlinarith
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = (1 + Cl) * |coarseMassK Cf cf| := ⟨_, rfl⟩
  have hK₁ : 0 ≤ K₁ := by rw [hK₁def]; exact mul_nonneg hK1 (abs_nonneg _)
  have hC8 : 0 < 8 / pad ^ 3 := div_pos (by norm_num) (pow_pos hp 3)
  refine ⟨16 * K₁ * (1 + K₂) + 8 / pad ^ 3,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) hK₁) (by linarith)) hC8,
    max (max Nl Ns) 2, ?_⟩
  intro F N s hN hF μ hμ c d r hcd hsub hr z
  subst hμ
  have hN1 : Nl ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNs' : Ns ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have h2N : 2 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hpadτ, -, -⟩ := hNs N hNs' h2N
  obtain ⟨hprob, -, -, hup⟩ := hl F N s hN1 hF (F.hatLaw N s) (Or.inl rfl)
  haveI := hprob
  obtain ⟨-, -, hτ0, hτ1, -, -, -, -, -, -, -, hL1, -⟩ := coarse_scale_bounds N hF.two
  have hCf : 0 < Cf := hF.env.data.C_pos
  have hcs : c ∈ Icc F.α F.θ := hsub ⟨le_rfl, hcd⟩
  have hds : d ∈ Icc F.α F.θ := hsub ⟨hcd, le_rfl⟩
  have hcdτ : d - c ≤ scTau N := by linarith [hF.ok.length, hcs.1, hds.2]
  have hD0 : 0 ≤ d - c := by linarith
  have hwinH : Icc F.α (F.α + scTau N) ⊆ paddedWindow F.E.T pad := fun t ht =>
    ⟨by linarith [hF.ok.start, ht.1], by linarith [hF.ok.stop, hF.ok.order, ht.2]⟩
  have hsH : s ∈ Icc F.α (F.α + scTau N) := ⟨hF.mem.1, by linarith [hF.mem.2, hF.ok.length]⟩
  have hsP : s ∈ paddedWindow F.E.T pad := hwinH hsH
  have hL0 : 0 ≤ logScale N := by linarith
  have hL4 : 1 ≤ logScale N ^ 4 := one_le_pow₀ hL1
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  by_cases hr2 : r ≤ pad / 2
  swap
  · -- large radii: the probability bound suffices
    have hr2' : pad / 2 < r := not_le.mp hr2
    have hc8 : 8 / pad ^ 3 * (pad / 2) ^ 3 = 1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq (pow_pos hp 3).ne']; ring
    have hr3 : (pad / 2) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by linarith) hr2'.le 3
    have h8 : 1 ≤ 8 / pad ^ 3 * r ^ 3 := by
      have := mul_le_mul_of_nonneg_left hr3 hC8.le
      linarith [hc8]
    have hCge : 8 / pad ^ 3 ≤ 16 * K₁ * (1 + K₂) + 8 / pad ^ 3 := by
      have : 0 ≤ 16 * K₁ * (1 + K₂) := mul_nonneg (mul_nonneg (by norm_num) hK₁) (by linarith)
      linarith
    have hX0 : 0 ≤ r ^ 3 + r ^ 2 * (d - c) := add_nonneg (pow_nonneg hr.le 3) (mul_nonneg (sq_nonneg r) hD0)
    have hX : r ^ 3 ≤ logScale N ^ 4 * (r ^ 3 + r ^ 2 * (d - c)) :=
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg r) hD0)).trans (le_mul_of_one_le_left hX0 hL4)
    have hbig : (1 : ℝ) ≤ (16 * K₁ * (1 + K₂) + 8 / pad ^ 3) * logScale N ^ 4 * (r ^ 3 + r ^ 2 * (d - c)) := by
      calc (1 : ℝ) ≤ 8 / pad ^ 3 * r ^ 3 := h8
        _ ≤ (16 * K₁ * (1 + K₂) + 8 / pad ^ 3) * r ^ 3 := mul_le_mul_of_nonneg_right hCge (pow_nonneg hr.le 3)
        _ ≤ (16 * K₁ * (1 + K₂) + 8 / pad ^ 3) * (logScale N ^ 4 * (r ^ 3 + r ^ 2 * (d - c))) :=
          mul_le_mul_of_nonneg_left hX (by linarith)
        _ = _ := by ring
    calc ∫⁻ z', ENNReal.ofReal (mkrKern F N s (Icc c d) r z z') ∂(F.hatLaw N s)
        ≤ ∫⁻ _z', 1 ∂(F.hatLaw N s) :=
          lintegral_mono fun z' => ENNReal.ofReal_le_one.2 (mkrKern_mem F N s (Icc c d) r z z').2
      _ = 1 := by simp
      _ ≤ _ := ENNReal.one_le_ofReal.2 hbig
  -- the main case: a window of length `τ' = (d-c) + r` starting at `c`
  obtain ⟨τ', hτ'def⟩ : ∃ τ' : ℝ, τ' = d - c + r := ⟨_, rfl⟩
  have hτ'0 : 0 < τ' := by rw [hτ'def]; linarith
  have hWin : Icc c (c + τ') ⊆ paddedWindow F.E.T pad := fun t ht =>
    ⟨by linarith [ht.1, hcs.1, hF.ok.start], by linarith [ht.2, hds.2, hF.ok.stop]⟩
  have hspeed : ∀ x : Phase, ‖x.2‖ ≤ logScale N ^ 2 → ∀ t ∈ Icc c d,
      ‖(F.E.φ t s x).2‖ ≤ logScale N ^ 2 + Cf * scTau N := by
    intro x hx t ht
    have htH : t ∈ Icc F.α (F.α + scTau N) :=
      ⟨(hsub ht).1, by linarith [(hsub ht).2, hF.ok.length]⟩
    have h1 := coarse_abs_velocity_drift hF.env.data hF.env.flow hsH hwinH x t htH
    have h2 := norm_add_le ((F.E.φ t s x).2 - x.2) x.2
    rw [sub_add_cancel] at h2
    linarith
  have hU : 0 < logScale N ^ 2 + Cf * scTau N :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (mul_nonneg hCf.le hτ0.le)
  have hV0 : 0 ≤ logScale N ^ 2 + Cf * scTau N + Cf * τ' :=
    add_nonneg hU.le (mul_nonneg hCf.le hτ'0.le)
  have hVpos : 0 < logScale N ^ 2 + Cf * scTau N + Cf * τ' := by
    linarith [mul_nonneg hCf.le hτ'0.le]
  have hmeas : Measurable (fun z' : Phase =>
      volume {t ∈ Icc c (c + τ') | ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ 2 * r}) :=
    mkr_vol_meas hF.env.flow hsP c (c + τ') (by linarith) hWin z (2 * r)
  have hmean : ∫⁻ z', volume {t ∈ Icc c (c + τ') | ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ 2 * r}
      ∂(F.hatLaw N s) ≤ ENNReal.ofReal ((1 + Cl) * coarseMassK Cf cf * τ' * (2 * r) ^ 3) :=
    coarse_ref_occupation hF.env.data hF.env.flow hsP hτ'0.le hWin (F.hatLaw N s) (1 + Cl)
      hK1 hup z (2 * r) (by linarith)
  have hM0 : 0 ≤ (1 + Cl) * coarseMassK Cf cf :=
    mul_nonneg hK1 (coarseMassK_nonneg Cf cf hCf.le)
  have hMK : (1 + Cl) * coarseMassK Cf cf ≤ K₁ := by
    rw [hK₁def]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hK1
  have hm := mkr_encounter_markov (F.hatLaw N s) (fun z' : Phase =>
      volume {t ∈ Icc c (c + τ') | ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ 2 * r})
    hmeas τ' r (logScale N ^ 2 + Cf * scTau N + Cf * τ') ((1 + Cl) * coarseMassK Cf cf)
    hτ'0 hr hVpos hM0 hmean
  -- a visit within `r` at `t₀ ∈ [c,d]` forces the occupation of the window
  have key : ∀ z' : Phase, ‖z.2‖ ≤ logScale N ^ 2 → ‖z'.2‖ ≤ logScale N ^ 2 →
      (∃ t ∈ Icc c d, ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ r) →
      ENNReal.ofReal (min (τ' / 2) (r / (2 * (logScale N ^ 2 + Cf * scTau N + Cf * τ')))) ≤
        volume {t ∈ Icc c (c + τ') | ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ 2 * r} := by
    intro z' hz hz' ⟨t₀, ht₀, hhit⟩
    have ht₀W : t₀ ∈ Icc c (c + τ') := ⟨ht₀.1, by linarith [ht₀.2]⟩
    have ht₀H : t₀ ∈ Icc F.α (F.α + scTau N) :=
      ⟨(hsub ht₀).1, by linarith [(hsub ht₀).2, hF.ok.length]⟩
    have ht₀P : t₀ ∈ paddedWindow F.E.T pad := hwinH ht₀H
    have hz1 := hspeed z hz t₀ ht₀
    have hz1' := hspeed z' hz' t₀ ht₀
    have hhit' : ‖(F.E.φ t₀ t₀ (F.E.φ t₀ s z)).1 - (F.E.φ t₀ t₀ (F.E.φ t₀ s z')).1‖ ≤ r := by
      rw [hF.env.flow.self t₀ ht₀P, hF.env.flow.self t₀ ht₀P]; exact hhit
    have hb := coarse_ref_hit_occupation hF.env.data hF.env.flow (s := t₀) (α := c) (τ := τ')
      ht₀W hτ'0 hWin (F.E.φ t₀ s z) (F.E.φ t₀ s z') r _ hr hU hz1 hz1' t₀ ht₀W hhit'
    have hflow : ∀ t ∈ Icc c (c + τ'), ∀ x : Phase,
        F.E.φ t t₀ (F.E.φ t₀ s x) = F.E.φ t s x := fun t ht x =>
      hF.env.flow.comp t (hWin ht) t₀ ht₀P s hsP x
    have hset : {t | t ∈ Icc c (c + τ') ∧ ‖(F.E.φ t t₀ (F.E.φ t₀ s z)).1 - (F.E.φ t t₀ (F.E.φ t₀ s z')).1‖ ≤ 2 * r}
        = {t | t ∈ Icc c (c + τ') ∧ ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ 2 * r} := by
      ext t
      constructor
      · rintro ⟨ht, h⟩
        exact ⟨ht, by rwa [hflow t ht z, hflow t ht z'] at h⟩
      · rintro ⟨ht, h⟩
        exact ⟨ht, by rwa [hflow t ht z, hflow t ht z']⟩
    rw [hset] at hb
    exact hb
  set G : Set Phase := {z'' : Phase | ENNReal.ofReal
      (min (τ' / 2) (r / (2 * (logScale N ^ 2 + Cf * scTau N + Cf * τ'))))
        ≤ volume {t ∈ Icc c (c + τ') | ‖(F.E.φ t s z).1 - (F.E.φ t s z'').1‖ ≤ 2 * r}} with hG
  have hGmeas : MeasurableSet G := by
    rw [hG]; exact measurableSet_le measurable_const hmeas
  have hpt : ∀ z' : Phase, ENNReal.ofReal (mkrKern F N s (Icc c d) r z z') ≤ G.indicator 1 z' := by
    intro z'
    by_cases hc : ‖z.2‖ ≤ logScale N ^ 2 ∧ ‖z'.2‖ ≤ logScale N ^ 2 ∧
        ∃ t ∈ Icc c d, ‖(F.E.φ t s z).1 - (F.E.φ t s z').1‖ ≤ r
    · have hk : mkrKern F N s (Icc c d) r z z' = 1 := by unfold mkrKern; rw [if_pos hc]
      have hmem' : z' ∈ G := by
        rw [hG]; exact key z' hc.1 hc.2.1 hc.2.2
      rw [hk, ENNReal.ofReal_one, indicator_of_mem hmem', Pi.one_apply]
    · have hk : mkrKern F N s (Icc c d) r z z' = 0 := by unfold mkrKern; rw [if_neg hc]
      rw [hk, ENNReal.ofReal_zero]; exact bot_le
  have hVb : logScale N ^ 2 + Cf * scTau N + Cf * τ' ≤ K₂ * logScale N ^ 2 := by
    have hτle : τ' ≤ 1 + pad / 2 := by linarith
    have h1 : Cf * scTau N ≤ |Cf| := calc
      Cf * scTau N ≤ |Cf| * scTau N := mul_le_mul_of_nonneg_right (le_abs_self _) hτ0.le
      _ ≤ |Cf| := mul_le_of_le_one_right (abs_nonneg _) hτ1
    have h2 : Cf * τ' ≤ |Cf| * (1 + pad / 2) := calc
      Cf * τ' ≤ |Cf| * τ' := mul_le_mul_of_nonneg_right (le_abs_self _) hτ'0.le
      _ ≤ |Cf| * (1 + pad / 2) := mul_le_mul_of_nonneg_left hτle (abs_nonneg _)
    rw [hK₂def]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (abs_nonneg Cf),
      mul_le_mul_of_nonneg_left hL2 (mul_nonneg (abs_nonneg Cf) (by linarith : (0 : ℝ) ≤ 1 + pad / 2))]
  have hV0' : 0 ≤ logScale N ^ 2 + Cf * scTau N + Cf * τ' := hV0
  have harith := mkr_kern_arith (logScale N) r (d - c) τ' (logScale N ^ 2 + Cf * scTau N + Cf * τ')
    ((1 + Cl) * coarseMassK Cf cf) K₁ K₂ hL1 hr.le hD0 hτ'def hM0 hMK hK₂ hV0' hVb
  have hX0 : 0 ≤ r ^ 3 + r ^ 2 * (d - c) := add_nonneg (pow_nonneg hr.le 3) (mul_nonneg (sq_nonneg r) hD0)
  have hnn : 0 ≤ 8 / pad ^ 3 * (logScale N ^ 4 * (r ^ 3 + r ^ 2 * (d - c))) :=
    mul_nonneg hC8.le (mul_nonneg (pow_nonneg hL0 4) hX0)
  have hexp : (16 * K₁ * (1 + K₂) + 8 / pad ^ 3) * logScale N ^ 4 * (r ^ 3 + r ^ 2 * (d - c)) =
      16 * K₁ * (1 + K₂) * (logScale N ^ 4 * (r ^ 3 + r ^ 2 * (d - c))) +
        8 / pad ^ 3 * (logScale N ^ 4 * (r ^ 3 + r ^ 2 * (d - c))) := by ring
  calc ∫⁻ z', ENNReal.ofReal (mkrKern F N s (Icc c d) r z z') ∂(F.hatLaw N s)
      ≤ ∫⁻ z', G.indicator 1 z' ∂(F.hatLaw N s) := lintegral_mono hpt
    _ = F.hatLaw N s G := lintegral_indicator_one hGmeas
    _ ≤ ENNReal.ofReal (16 * ((1 + Cl) * coarseMassK Cf cf) *
          (r ^ 3 + τ' * r ^ 2 * (logScale N ^ 2 + Cf * scTau N + Cf * τ'))) := hm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [harith, hnn, hexp])

end ChaosF.S7
