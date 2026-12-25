module

public import ChaosF.Section7.Proofs.TasmMore
public import ChaosF.Section7.Proofs.MktMass
public import ChaosF.Section7.Proofs.MktVel
public import ChaosF.Section7.Proofs.TwoVisitFlow
public import ChaosF.Section6.Proofs.CoarseLawTransport

/-! # Job MKt, clause `third`: the two fibres and the mass of a triple class

`w 0 = i`, `w 1 = j`, `w 2 = k`.  `mkt_third_p`: the coarse fine partner `j` of `i`, with launch distance `≤ D`
(`mkt_fibre_launch` in MktThirdLaunch.lean, mass `≤ C L⁹ h' R²`).  `mkt_third_q`: `k` visits `i` within `5R` near the marker, with launch velocity
within `2u` of that of `j` (`mkt_fibre_vel`, mass `≤ C L² h' R² u³`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- Fubini for three marks with the last condition depending on the first two. -/
theorem mkt_fubini_dep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Ω → Prop) (q : Ω → Ω → Ω → Prop) (D₁ D₂ : ℝ≥0∞)
    (hS : MeasurableSet {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 1) (w 2)})
    (hp : MeasurableSet {x : Ω × Ω | p x.1 x.2})
    (h₁ : ∀ x, μ {y | p x y} ≤ D₁) (h₂ : ∀ x y, p x y → μ {z | q x y z} ≤ D₂) :
    (Measure.pi fun _ : Fin 3 => μ) {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 1) (w 2)} ≤ D₁ * D₂ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 2
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 2
  let S : Set (Ω × (Fin 2 → Ω)) := {z | p (z.2 0) (z.2 1) ∧ q (z.2 0) (z.2 1) z.1}
  have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  have hE : {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 1) (w 2)} = e ⁻¹' S := by
    ext w
    change (p (w 0) (w 1) ∧ q (w 0) (w 1) (w 2)) ↔
      (p (w ((2 : Fin 3).succAbove 0)) (w ((2 : Fin 3).succAbove 1)) ∧
        q (w ((2 : Fin 3).succAbove 0)) (w ((2 : Fin 3).succAbove 1)) (w 2))
    rw [h20, h21]
  have hSm : MeasurableSet S := by
    have : S = e.symm ⁻¹' {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 1) (w 2)} := by
      rw [hE, ← Set.preimage_comp]
      simp
    rw [this]
    exact hS.preimage e.symm.measurable
  have hμS : (Measure.pi fun _ : Fin 3 => μ) {w : Fin 3 → Ω | p (w 0) (w 1) ∧ q (w 0) (w 1) (w 2)} =
      (μ.prod (Measure.pi fun _ : Fin 2 => μ)) S := by
    rw [hE]
    exact he.measure_preimage hSm.nullMeasurableSet
  rw [hμS, Measure.prod_apply_symm hSm]
  have hP : MeasurableSet {v : Fin 2 → Ω | p (v 0) (v 1)} :=
    hp.preimage (f := fun v : Fin 2 → Ω => (v 0, v 1))
      ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2)))
  have hPμ : (Measure.pi fun _ : Fin 2 => μ) {v : Fin 2 → Ω | p (v 0) (v 1)} ≤ D₁ := by
    have hv : {v : Fin 2 → Ω | p (v 0) (v 1)} = (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Ω) ⁻¹'
        {x : Ω × Ω | p x.1 x.2} := by
      ext v
      simp [MeasurableEquiv.piFinTwo_apply]
    rw [hv, (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).measure_preimage hp.nullMeasurableSet,
      Measure.prod_apply hp]
    refine (lintegral_mono fun x => h₁ x).trans (by simp)
  calc ∫⁻ v, μ ((fun x => (x, v)) ⁻¹' S) ∂(Measure.pi fun _ : Fin 2 => μ)
      ≤ ∫⁻ v, {v : Fin 2 → Ω | p (v 0) (v 1)}.indicator (fun _ => D₂) v ∂(Measure.pi fun _ : Fin 2 => μ) := by
        refine lintegral_mono fun v => ?_
        by_cases hv : p (v 0) (v 1)
        · rw [Set.indicator_of_mem (show v ∈ {v : Fin 2 → Ω | p (v 0) (v 1)} from hv)]
          refine (measure_mono (fun z hz => ?_)).trans (h₂ _ _ hv)
          exact (show p (v 0) (v 1) ∧ q (v 0) (v 1) z from hz).2
        · have : (fun x => (x, v)) ⁻¹' S = ∅ := by
            ext z
            simp [S, hv]
          rw [this]
          simp
    _ = D₂ * (Measure.pi fun _ : Fin 2 => μ) {v : Fin 2 → Ω | p (v 0) (v 1)} := lintegral_indicator_const hP _
    _ ≤ D₂ * D₁ := mul_le_mul_right hPμ _
    _ = D₁ * D₂ := mul_comm _ _

/-- The first two marks: coarse speeds, launch distance `≤ D`, a fast pair with a visit within `20R`. -/
def mkt_third_p (F : Pred) (N : ℕ) (s D : ℝ) (x y : Phase) : Prop :=
  ‖x.2‖ ≤ logScale N ^ 2 ∧ ‖y.2‖ ≤ logScale N ^ 2 ∧ ‖x.1 - y.1‖ ≤ D ∧
  scBf N / 4 ≤ ‖(F.E.φ F.α s x - F.E.φ F.α s y).2‖ ∧
  ∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s x - F.E.φ t s y).1‖ ≤ 20 * scRf N

/-- The third mark: coarse speed, launch velocity within `2u` of that of `y`, a visit of `x` within `5R` on the window. -/
def mkt_third_q (F : Pred) (N : ℕ) (s t₁ t₂ u : ℝ) (x y z : Phase) : Prop :=
  ‖z.2‖ ≤ logScale N ^ 2 ∧ ‖y.2 - z.2‖ ≤ 2 * u ∧
  ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s x).1 - (F.E.φ t s z).1‖ ≤ 5 * scRf N

set_option maxHeartbeats 800000 in
/-- **Fibre of the marked label with a velocity restriction**. -/
theorem mkt_fibre_vel (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s D h' t₁ u : ℝ) (x y : Phase), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → scRf N ≤ h' → h' ≤ powScale (-204288) N →
      D ≤ 41 * logScale N ^ 2 * h' → F.α ≤ t₁ → t₁ + 8 * h' ≤ F.α + scTau N → s ∈ Icc t₁ (t₁ + 8 * h') →
      scRf N / h' ≤ u → mkt_third_p F N s D x y →
      RepulsiveChaos.markLaw F.E.f s {z | mkt_third_q F N s t₁ (t₁ + 8 * h') u x y z} ≤
        ENNReal.ofReal (C * logScale N ^ 2 * h' * scRf N ^ 2 * u ^ 3) := by
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  obtain ⟨N₅, hlog⟩ := tasm_log_le (1000 * (|Cf| + 1)) (by positivity) 2 (1 / 100) (by norm_num)
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = |Cf| * RepulsiveChaos.spatialBallConstant ^ 2 + 1 := ⟨_, rfl⟩
  have hCK0 : 0 < CK := by rw [hCK]; positivity
  refine ⟨10 * CK * 46656, by positivity, N₃ + N₄ + N₅ + 3,
    fun F N s D h' t₁ u x y hN hS hRh hh' hD ht1 ht2 hst hu hp => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, -, -⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hτpad := (hpad F N s (by omega) hS).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have := (hscales N (by omega) hS.two).1
    have : 0 ≤ scRf N / scTau N := div_nonneg hR.le hτ.le
    linarith
  have hh'0 : 0 < h' := hR.trans_le hRh
  have hu0 : 0 < u := (div_pos hR hh'0).trans_le hu
  have hRu : scRf N ≤ u * h' := (div_le_iff₀ hh'0).1 hu
  -- `1000 C L² h'` is tiny
  have hsmall : 1000 * (Cf + 1) * logScale N ^ 2 * h' ≤ 1 := by
    have h1 := hlog N (by omega)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 100) * powScale (-204288) N ≤ 1 := by
      unfold powScale
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    refine le_trans ?_ ((mul_le_mul h1 hh' hh'0.le (Real.rpow_nonneg hN0.le _)).trans h2)
    have := le_abs_self Cf
    gcongr
  have hh'3 : 1000 * (Cf + 1) * logScale N ^ 2 * h' ^ 3 ≤ scRf N := by
    have h1 := hlog N (by omega)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 100) * powScale (-204288) N ^ 3 ≤ scRf N := by
      unfold powScale scRf
      rw [← Real.rpow_natCast ((N : ℝ) ^ _) 3, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
    have h3' : h' ^ 3 ≤ powScale (-204288) N ^ 3 := pow_le_pow_left₀ hh'0.le hh' 3
    refine le_trans ?_ ((mul_le_mul h1 h3' (pow_nonneg hh'0.le _) (Real.rpow_nonneg hN0.le _)).trans h2)
    have := le_abs_self Cf
    gcongr
  have hh'1 : h' ≤ 1 := by
    have : h' ≤ 1000 * (Cf + 1) * logScale N ^ 2 * h' := by
      refine le_mul_of_one_le_left hh'0.le ?_
      nlinarith
    linarith
  have hsp : s ∈ paddedWindow F.E.T pad := by
    have := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hsI : s ∈ Icc F.α (F.α + scTau N) := ⟨hS.mem.1, by linarith [hS.mem.2, hS.ok.length]⟩
  obtain ⟨hx2, hy2, hxy, -, -⟩ := hp
  have hself : ∀ z : Phase, F.E.φ s s z = z := fun z => hS.env.flow.self s hsp z
  -- the mesh
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = scRf N / logScale N ^ 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδR : δ ≤ scRf N := by rw [hδ]; exact div_le_self hR.le hL2
  have hδL : logScale N ^ 2 * δ = scRf N := by rw [hδ]; field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈8 * h' / δ⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Set Phase, V = fun m : ℕ => {z | t₁ + (m : ℝ) * δ ≤ t₁ + 8 * h' ∧
      ‖(F.E.φ (t₁ + m * δ) s z).1 - (F.E.φ (t₁ + m * δ) s x).1‖ ≤ 9 * scRf N ∧
      ‖(F.E.φ (t₁ + m * δ) s z).2 - (F.E.φ (t₁ + m * δ) s y).2‖ ≤ 4 * u} := ⟨_, rfl⟩
  have hsub : {z | mkt_third_q F N s t₁ (t₁ + 8 * h') u x y z} ⊆ ⋃ m ∈ Finset.range M, V m := by
    intro z hz
    obtain ⟨hz2, hyz, t, ht, hvis⟩ := hz
    have htI : t ∈ Icc F.α (F.α + scTau N) := ⟨ht1.trans ht.1, ht.2.trans ht2⟩
    have hsp2 : ∀ w : Phase, ‖w.2‖ ≤ logScale N ^ 2 → ‖w.2‖ + Cf * scTau N ≤ 2 * logScale N ^ 2 :=
      fun w hw => by linarith
    have hdr : ∀ w : Phase, ‖w.2‖ ≤ logScale N ^ 2 → ∀ a ∈ Icc t₁ (t₁ + 8 * h'), ∀ b ∈ Icc t₁ (t₁ + 8 * h'),
        ‖(F.E.φ b s w).1 - (F.E.φ a s w).1‖ ≤ 16 * (logScale N ^ 2 * h') := by
      intro w hw a ha b hb
      have h1 := tasm_pos_drift s P Bs T pad Cf cf hS w hτpad _ (hsp2 w hw) a b
        ⟨ht1.trans ha.1, ha.2.trans ht2⟩ ⟨ht1.trans hb.1, hb.2.trans ht2⟩
      have h2 : |b - a| ≤ 8 * h' := abs_le.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring)))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊(t - t₁) / δ⌋₊ := ⟨_, rfl⟩
    have hm1 : (m : ℝ) * δ ≤ t - t₁ := by
      have := Nat.floor_le (div_nonneg (sub_nonneg.2 ht.1) hδ0.le)
      rw [← hm, le_div_iff₀ hδ0] at this
      exact this
    have hm2 : t - t₁ < ((m : ℝ) + 1) * δ := by
      have := Nat.lt_floor_add_one ((t - t₁) / δ)
      rw [← hm, div_lt_iff₀ hδ0] at this
      exact this
    have hmM : m < M := by
      rw [hM]
      refine Nat.lt_succ_of_le ?_
      have : (m : ℝ) ≤ 8 * h' / δ := by
        rw [le_div_iff₀ hδ0]; linarith [ht.2]
      exact_mod_cast this.trans (Nat.le_ceil _)
    refine Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmM, ?_⟩
    rw [hV]
    have hmδ : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
    have htm : t₁ + m * δ ∈ Icc t₁ (t₁ + 8 * h') := ⟨by linarith, by linarith [ht.2]⟩
    have htmI : t₁ + m * δ ∈ Icc F.α (F.α + scTau N) := ⟨ht1.trans htm.1, htm.2.trans ht2⟩
    have hdt : |t₁ + m * δ - t| ≤ δ := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    refine ⟨htm.2, ?_, ?_⟩
    · have hz1 := tasm_pos_drift s P Bs T pad Cf cf hS z hτpad _ (hsp2 z hz2) t (t₁ + m * δ) htI htmI
      have hx1 := tasm_pos_drift s P Bs T pad Cf cf hS x hτpad _ (hsp2 x hx2) t (t₁ + m * δ) htI htmI
      have h2 : 2 * logScale N ^ 2 * |t₁ + m * δ - t| ≤ 2 * scRf N := by
        refine (mul_le_mul_of_nonneg_left hdt (by positivity)).trans (le_of_eq ?_)
        rw [← hδL]; ring
      have hzt : ‖(F.E.φ t s z).1 - (F.E.φ t s x).1‖ ≤ 5 * scRf N := by rwa [norm_sub_rev]
      have h3' := norm_sub_le_norm_sub_add_norm_sub (F.E.φ (t₁ + m * δ) s z).1 (F.E.φ t s z).1
        (F.E.φ (t₁ + m * δ) s x).1
      have h4 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ t s z).1 (F.E.φ t s x).1
        (F.E.φ (t₁ + m * δ) s x).1
      rw [norm_sub_rev (F.E.φ t s x).1 (F.E.φ (t₁ + m * δ) s x).1] at h4
      linarith
    · -- velocities at the time of the visit
      have hclose : ∀ τ' ∈ uIcc s t, ‖(F.E.φ τ' s z).1 - (F.E.φ τ' s y).1‖ ≤ 100 * (logScale N ^ 2 * h') := by
        intro τ' hτ'
        have hτI : τ' ∈ Icc t₁ (t₁ + 8 * h') := uIcc_subset_Icc hst ht hτ'
        have h1 := hdr z hz2 t ht τ' hτI
        have h2 := hdr x hx2 s hst t ht
        have h4 := hdr y hy2 τ' hτI s hst
        have h5 : ‖(F.E.φ t s z).1 - (F.E.φ t s x).1‖ ≤ 5 * scRf N := by rwa [norm_sub_rev]
        have h6 : ‖(F.E.φ s s x).1 - (F.E.φ s s y).1‖ ≤ D := by rw [hself, hself]; exact hxy
        have t1 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ τ' s z).1 (F.E.φ t s z).1 (F.E.φ τ' s y).1
        have t2 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ t s z).1 (F.E.φ t s x).1 (F.E.φ τ' s y).1
        have t3 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ t s x).1 (F.E.φ s s x).1 (F.E.φ τ' s y).1
        have t4 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ s s x).1 (F.E.φ s s y).1 (F.E.φ τ' s y).1
        have h7 : scRf N ≤ logScale N ^ 2 * h' := hRh.trans (le_mul_of_one_le_left hh'0.le hL2)
        linarith
      have hts : |t - s| ≤ 8 * h' := abs_le.2 ⟨by linarith [hst.2, ht.1], by linarith [hst.1, ht.2]⟩
      have h8 : Cf * (100 * (logScale N ^ 2 * h')) * |t - s| ≤ u := by
        have h9 : Cf * (100 * (logScale N ^ 2 * h')) * |t - s| ≤ 800 * Cf * logScale N ^ 2 * h' ^ 2 := by
          refine (mul_le_mul_of_nonneg_left hts (by positivity)).trans (le_of_eq (by ring))
        refine h9.trans ?_
        have h10 : 800 * Cf * logScale N ^ 2 * h' ^ 2 * h' ≤ u * h' := by
          refine le_trans ?_ (hh'3.trans hRu)
          have h11 : 800 * Cf ≤ 1000 * (Cf + 1) := by linarith
          have e1 : 800 * Cf * logScale N ^ 2 * h' ^ 2 * h' = 800 * Cf * (logScale N ^ 2 * h' ^ 3) := by ring
          have e2 : 1000 * (Cf + 1) * logScale N ^ 2 * h' ^ 3 = 1000 * (Cf + 1) * (logScale N ^ 2 * h' ^ 3) := by
            ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_right h11 (mul_nonneg (by positivity) (pow_nonneg hh'0.le _))
        exact le_of_mul_le_mul_right h10 hh'0
      have hzy : ‖(F.E.φ t s z).2 - (F.E.φ t s y).2‖ ≤ 3 * u := by
        have h12 := norm_le_norm_add_norm_sub' ((F.E.φ t s z).2 - (F.E.φ t s y).2) (z.2 - y.2)
        have h18 : ‖z.2 - y.2‖ ≤ 2 * u := by rwa [norm_sub_rev]
        have h19 : ‖(F.E.φ t s z).2 - (F.E.φ t s y).2 - (z.2 - y.2)‖ ≤ u := by
          refine le_trans (le_of_eq_of_le rfl ?_) h8
          have := tasm_vel_diff s P Bs T pad Cf cf hS z y hτpad _ s t hsI htI hclose
          rwa [hself, hself] at this
        linarith
      have hCδ : 2 * (Cf * δ) ≤ u := by
        have h13 : 2 * Cf * h' ≤ 1 := by
          have h14 : 2 * Cf * h' ≤ 1000 * (Cf + 1) * logScale N ^ 2 * h' := by
            refine mul_le_mul_of_nonneg_right ?_ hh'0.le
            have := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ 1000 * (Cf + 1) by positivity)
            linarith
          exact h14.trans hsmall
        have h15 := mul_le_mul_of_nonneg_left hδR (show 0 ≤ 2 * Cf by positivity)
        have h16 := mul_le_mul_of_nonneg_left hRu (show 0 ≤ 2 * Cf by positivity)
        have h17 := mul_le_mul_of_nonneg_right h13 hu0.le
        nlinarith
      have hz3 := (tasm_vel_drift s P Bs T pad Cf cf hS z hτpad t (t₁ + m * δ) htI htmI).trans
        (mul_le_mul_of_nonneg_left hdt hCf.le)
      have hy3 := (tasm_vel_drift s P Bs T pad Cf cf hS y hτpad t (t₁ + m * δ) htI htmI).trans
        (mul_le_mul_of_nonneg_left hdt hCf.le)
      have t1 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ (t₁ + m * δ) s z).2 (F.E.φ t s z).2
        (F.E.φ (t₁ + m * δ) s y).2
      have t2 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ t s z).2 (F.E.φ t s y).2
        (F.E.φ (t₁ + m * δ) s y).2
      rw [norm_sub_rev (F.E.φ t s y).2 (F.E.φ (t₁ + m * δ) s y).2] at t2
      linarith
  have hbound : ∀ m, RepulsiveChaos.markLaw F.E.f s (V m) ≤
      ENNReal.ofReal (CK * 46656 * (scRf N ^ 3 * u ^ 3)) := by
    intro m
    by_cases hm : t₁ + m * δ ≤ t₁ + 8 * h'
    swap
    · have : V m = ∅ := by rw [hV]; ext z; simp [hm]
      rw [this]; simp
    have hmδ : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
    have htp : t₁ + m * δ ∈ paddedWindow F.E.T pad := by
      have := hS.env.data.pad_pos
      exact ⟨by linarith [hS.ok.start], by linarith [hS.ok.order, hS.ok.stop]⟩
    have htr := (coarse_reference_transport hS.env.data hS.env.flow hsp htp).2
    have hbox := visit_phase_box hS.env.data.toRepulsive hS.env.flow hsp htp htr
      (F.E.φ (t₁ + m * δ) s x).1 (F.E.φ (t₁ + m * δ) s y).2 (9 * scRf N) (4 * u) (by positivity) (by positivity)
    refine (measure_mono (fun z hz => ?_)).trans (hbox.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [hV] at hz
      exact hz.2
    have h1 : Cf * RepulsiveChaos.spatialBallConstant ^ 2 ≤ CK := by
      rw [hCK]
      have := mul_le_mul_of_nonneg_right (le_abs_self Cf) (sq_nonneg RepulsiveChaos.spatialBallConstant)
      linarith
    have e1 : CK * 46656 * (scRf N ^ 3 * u ^ 3) = CK * (9 * scRf N) ^ 3 * (4 * u) ^ 3 := by ring
    rw [e1]
    gcongr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun m _ => hbound m).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hMb : (M : ℝ) ≤ 10 * (h' * logScale N ^ 2) / scRf N := by
    have h1 : 8 * h' / δ = 8 * (h' * logScale N ^ 2) / scRf N := by rw [hδ]; field_simp
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ 8 * h' / δ by positivity)).le
    have h4 : 2 ≤ 2 * (h' * logScale N ^ 2) / scRf N := by
      rw [le_div_iff₀ hR]
      have := hRh.trans (le_mul_of_one_le_right hh'0.le hL2)
      linarith
    have h5 : 10 * (h' * logScale N ^ 2) / scRf N =
        8 * (h' * logScale N ^ 2) / scRf N + 2 * (h' * logScale N ^ 2) / scRf N := by ring
    rw [hM]
    push_cast
    linarith
  have h0 : 0 ≤ CK * 46656 * (scRf N ^ 3 * u ^ 3) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hR.le _) (pow_nonneg hu0.le _))
  refine (mul_le_mul_of_nonneg_right hMb h0).trans (le_of_eq ?_)
  field_simp

end ChaosF.Proofs
