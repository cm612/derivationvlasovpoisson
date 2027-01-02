module

public import VPFPChaos.Tracking.H3.Close.FluxRepTools
public import VPFPChaos.Tracking.H3.Close.H3ExtNorm

/-!
# H3 flux representation residual

This module discharges `trkH3Close_FluxRepInput` for the corrected tilted
exterior profile.  An a.e. solution is replaced by a jointly measurable path
representative (`trkH3M_exists_measurable_path`); the `c`-part density is
obtained from the vector Radon--Nikodym construction, the exterior part is
the corrected profile whose pairing follows from exchangeability
(`trkH3W_extProfile_pairing`), and the pairing is assembled into
`trkH3_fluxPair`.  The boundary cases `k = 0` and `k = n` are handled by
`trkH3Edge_fluxRepInput_k_zero` and `trkH3Edge_fluxRepInput_k_n_of_muW`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.F2

set_option maxHeartbeats 800000 in
/-- **H3 flux representation residual** for the corrected tilted profile. -/
theorem trkH3Close_FluxRepInput_proved : trkH3Close_FluxRepInput := by
  intro T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt b hb
  refine ⟨2 * b + 2, by linarith, ?_⟩
  intro N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq
    lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf s hs k hk α hα
  have hL0pos : 0 < (2 * b + 2 : ℝ) := by linarith
  obtain ⟨Z', hZ'meas, hZ'eq, hZ'sol⟩ :=
    trkH3M_exists_measurable_path (T := T) (C0 := C0) (m := m) (κ := κ)
      (ν := ν) (L0 := 2 * b + 2) (C₀' := C₀') (N := N) (n := n)
      (fIn := fIn) (W := W) (E := E) (γ := γ) hT hN hL0pos hrange hnlo hD hZ
  have hpath : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z' ω r = Z ω r := hZ'eq
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  -- Boundary case `k = 0`.
  by_cases hk0 : k = 0
  · exact trkH3Edge_fluxRepInput_k_zero (φ := φ) (m := m) (N := N) (n := n)
      (b := b) (M0 := M0) (T := T) (E := E) (Z := Z) (t := t) (s := s)
      (α := α) (u := u) (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W)
      hk hk0 hα
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  -- Boundary case `k = n`.
  by_cases hkn : k = n
  · have hwt' : AEMeasurable (fun ω : Config n × Noise n =>
        ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z' t s ω))
        (sampleLaw n fIn W) :=
      trkH3M2_weight_ofReal_aemeasurable (φ := φ) hT hm hκ hφ
        (M0 := M0) (b := b) (L0 := 2 * b + 2) hL0pos hN hrange
        (fIn := fIn) (W := W) (E := E) (γ := γ) hD hnlo hZ'sol hk hB ht hs
    obtain ⟨Jc, hJc_m, hJc_b', hJc_p'⟩ :=
      trkH3M_c_density_exists (φ := φ) hT hm hκ hφ (M0 := M0) (b := b)
        (L0 := 2 * b + 2) hL0pos hN hrange (fIn := fIn) (W := W) (E := E)
        (γ := γ) (C₀' := C₀') hD hnlo hZ'sol hZ'meas ht hB mfun hs hk hα
    have hcPart : ∃ Jc : Fin k → (Fin k → Phase) → Pos,
        (∀ i, Measurable (Jc i)) ∧
        (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
          ‖Jc i z‖ ≤ trkH3_B b N *
            trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s z) ∧
        (∀ Y : Fin k → (Fin k → Phase) → Pos,
          (∀ i, Measurable (Y i)) →
          (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
          (∫ z, ∑ i : Fin k, inner ℝ (Jc i z) (Y i z)
              ∂(volume : Measure (Fin k → Phase))) =
            ∫ ω, ∑ i : Fin k, inner ℝ
                (trkH3_m6_fluxC φ N E k Z' s hk ω i)
                (Y i (trkH3_m6_proj n k hk Z' s ω))
              ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s)) := by
      refine ⟨Jc, hJc_m, ?_, ?_⟩
      · filter_upwards [hJc_b'] with z hz i
        exact hz i
      · intro Y hYm hYb
        exact hJc_p' Y hYm hYb
    obtain ⟨Jc, Jext, hJc_m, hJext_m, hJc_b, hJext_eq, hJext_zero, hpair⟩ :=
      trkH3Edge_fluxRepInput_k_n_of_muW (φ := φ) (m := m) (N := N) (n := n)
        (k := k) (b := b) (M0 := M0) (T := T) (E := E) (Z := Z') (t := t)
        (s := s) (α := α) (u := u) (Gfun := Gfun) (mfun := mfun)
        (fIn := fIn) (W := W) hk hkn hα hwt' hcPart
    have hd_eq : trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s =
        trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s :=
      trkH3M_hdens_congr_path (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
        (T := T) (E := E) (hk := hk) (α := α) (u := u) (Gfun := Gfun)
        (mfun := mfun) (fIn := fIn) (W := W) (Z₁ := Z') (Z₂ := Z)
        hT hs ht.2 hpath
    have hfp := trkH3M_fluxPair_congr_path (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (hk := hk) (α := α) (u := u)
      (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z₁ := Z')
      (Z₂ := Z) hT hs ht.2 hpath
    refine ⟨Jc, Jext, hJc_m, hJext_m, ?_, ?_, hJext_zero, ?_⟩
    · filter_upwards [hJc_b] with z hz i
      rw [hd_eq] at hz
      exact hz i
    · intro i hk1
      filter_upwards [hJext_eq i hk1] with z hz
      rw [hz]
      exact (trkH3M2_extProfile_congr_path (φ := φ) (m := m) (N := N) (b := b)
        (M0 := M0) (T := T) (E := E) (hk := hk) (hk1 := hk1) (α := α)
        (u := u) (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W)
        (Z₁ := Z') (Z₂ := Z) hT hs ht.2 hpath i z)
    · intro ψ hψ hcs
      rw [hpair ψ hψ hcs]
      exact hfp ψ
  -- Interior case `0 < k < n`.
  have hk1 : k + 1 ≤ n := by omega
  have hu_meas : Measurable (u s) := (hB.contDiff_z s hs).continuous.measurable
  obtain ⟨Jc, hJc_meas, hJc_bound', hJc_pair'⟩ :=
    trkH3M_c_density_exists (φ := φ) hT hm hκ hφ (M0 := M0) (b := b)
      (L0 := 2 * b + 2) hL0pos hN hrange (fIn := fIn) (W := W) (E := E)
      (γ := γ) (C₀' := C₀') hD hnlo hZ'sol hZ'meas ht hB mfun hs hk hα
  let Jext : Fin k → (Fin k → Phase) → Pos := fun i z =>
    trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z
  have hJext_meas : ∀ i, Measurable (Jext i) := fun i =>
    trkH3M1_extProfile_measurable (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (n := n) (k := k) hφ hN hk1 α hu_meas i
  have hd_eq_k : trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s =
      trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s :=
    trkH3M_hdens_congr_path (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
      (T := T) (E := E) (hk := hk) (α := α) (u := u) (Gfun := Gfun)
      (mfun := mfun) (fIn := fIn) (W := W) (Z₁ := Z') (Z₂ := Z)
      hT hs ht.2 hpath
  have hJc_bound : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
      ‖Jc i z‖ ≤ trkH3_B b N *
        trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z := by
    filter_upwards [hJc_bound'] with z hz i
    rw [hd_eq_k] at hz
    exact hz i
  refine ⟨Jc, Jext, hJc_meas, hJext_meas, hJc_bound, ?_, ?_, ?_⟩
  · intro i hk1'
    exact Filter.Eventually.of_forall fun z => rfl
  · intro i hkn'
    omega
  · intro ψ hψ hcs
    let Y : Fin k → (Fin k → Phase) → Pos := fun i z =>
      gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2
    have hY_meas : ∀ i, Measurable (Y i) := fun i =>
      trkH3_m6_slice_grad_measurable hψ i
    obtain ⟨CY, hCY0, hCY⟩ := trkH3_m6_slice_grad_bound hψ hcs
    have hYb : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin k) (z : Fin k → Phase), ‖Y i z‖ ≤ C :=
      ⟨CY, hCY0, hCY⟩
    let Avol : (Fin k → Phase) → ℝ := fun z => ∑ i, inner ℝ (Jc i z) (Y i z)
    let Bvol : (Fin k → Phase) → ℝ := fun z => ∑ i, inner ℝ (Jext i z) (Y i z)
    have hAvol_int : Integrable Avol (volume : Measure (Fin k → Phase)) := by
      have hden_int : Integrable (trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun
          fIn W Z t s) (volume : Measure (Fin k → Phase)) :=
        trkH3M_hdens_integrable (φ := φ) hT hm hκ hφ (M0 := M0) (b := b)
          (L0 := 2 * b + 2) hL0pos hN hrange hD hnlo hZ ht hB mfun hs hk hα
      have hAmeas : Measurable Avol :=
        Finset.measurable_sum _ fun i _ =>
          continuous_inner.measurable.comp ((hJc_meas i).prodMk (hY_meas i))
      have hB_nn : 0 ≤ trkH3_B b N :=
        mul_nonneg (trkH3_a_pos (by omega : 2 ≤ N)).le (Real.exp_pos _).le
      have hbound_ae : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
          ‖Avol z‖ ≤ ((k : ℝ) * (trkH3_B b N * CY)) *
            trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z := by
        filter_upwards [hJc_bound] with z hz
        calc ‖Avol z‖ ≤ ∑ i : Fin k, ‖inner ℝ (Jc i z) (Y i z)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i : Fin k, ‖Jc i z‖ * ‖Y i z‖ :=
              Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
          _ ≤ ∑ _i : Fin k, (trkH3_B b N *
                trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) * CY := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact mul_le_mul (hz i) (hCY i z) (norm_nonneg _)
                (mul_nonneg hB_nn
                  (trkSupport_trkH3_hdens_nonneg φ m N b M0 T E k hk α u Gfun mfun
                    fIn W Z t s z))
          _ = ((k : ℝ) * (trkH3_B b N * CY)) *
                trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      exact Integrable.mono' (hden_int.const_mul ((k : ℝ) * (trkH3_B b N * CY)))
        hAmeas.aestronglyMeasurable hbound_ae
    have hBvol_i : ∀ i : Fin k,
        Integrable (fun z : Fin k → Phase => inner ℝ (Jext i z) (Y i z))
          (volume : Measure (Fin k → Phase)) := fun i =>
      trkH3M2_extProfile_integrable_inner (φ := φ) (b := b) (M0 := M0) hφ hT hm hκ hN
        hL0pos hrange hnlo hD hZ hk hk1 α hα mfun hB ht hs i (hY_meas i)
        ⟨CY, hCY0, fun z => hCY i z⟩
    have hBvol_int : Integrable Bvol (volume : Measure (Fin k → Phase)) := by
      have hEq : Bvol = fun z => ∑ i : Fin k, inner ℝ (Jext i z) (Y i z) := rfl
      rw [hEq]
      exact integrable_finsetSum _ fun i _ => hBvol_i i
    -- Weighted measure finiteness and a.e. stopping on `Z'`.
    have hμwfin : trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s
        Set.univ ≠ ⊤ :=
      trkH3_m6_μw_univ_ne_top (φ := φ) (b := b) (M0 := M0) (E := E) (n := n)
        hT hN hL0pos hrange hnlo hD hk hB ht hs
    haveI hμwfinI : IsFiniteMeasure
        (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) :=
      ⟨lt_top_iff_ne_top.mpr hμwfin⟩
    have hwt_real' : AEMeasurable (fun ω : Config n × Noise n =>
        trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z' t s ω)
        (sampleLaw n fIn W) :=
      trkH3_weight_aemeasurable (φ := φ) hφ hT hm hκ hN hL0pos hrange hnlo hD
        hZ'sol hk hB ht hs
    have hwt' : AEMeasurable (fun ω : Config n × Noise n =>
        ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z' t s ω))
        (sampleLaw n fIn W) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hwt_real'
    have hχ_ae' : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s),
        trkH3_chi φ m N b M0 T E (Z' ω) s = 1 :=
      trkH3_m6_muW_chi_ae (φ := φ) (m := m) (N := N) (n := n) (b := b)
        (M0 := M0) (T := T) (E := E) (Z := Z') (t := t) (s := s) hk hwt'
    -- `c`-part and exterior-part pairings on the weighted sample space.
    let proj' : Config n × Noise n → (Fin k → Phase) := trkH3_m6_proj n k hk Z' s
    have hproj_meas : Measurable proj' := trkH3M_proj_measurable hk hZ'meas s
    let Gc : Config n × Noise n → ℝ := fun ω =>
      ∑ i : Fin k, inner ℝ (trkH3_m6_fluxC φ N E k Z' s hk ω i) (Y i (proj' ω))
    let Ge : Fin k → Config n × Noise n → ℝ := fun i ω =>
      inner ℝ (trkH3_m6_fluxExt φ N k Z' s hk ω i) (Y i (proj' ω))
    have hfluxC_meas : ∀ i : Fin k,
        Measurable (fun ω : Config n × Noise n => trkH3_m6_fluxC φ N E k Z' s hk ω i) :=
      fun i => trkH3M2_fluxC_vec_measurable (φ := φ) hφ (by omega : 1 ≤ N)
        hD.E_smooth.continuous hk hZ'meas s i
    have hfluxExt_meas : ∀ i : Fin k,
        Measurable (fun ω : Config n × Noise n => trkH3_m6_fluxExt φ N k Z' s hk ω i) :=
      fun i => trkH3M_fluxExt_vec_measurable (φ := φ) hφ (by omega : 1 ≤ N) hk hZ'meas s i
    have hGe_meas : ∀ i : Fin k, Measurable (Ge i) := fun i =>
      continuous_inner.measurable.comp ((hfluxExt_meas i).prodMk ((hY_meas i).comp hproj_meas))
    have hGc_meas : Measurable Gc :=
      Finset.measurable_sum _ fun i _ =>
        continuous_inner.measurable.comp ((hfluxC_meas i).prodMk ((hY_meas i).comp hproj_meas))
    have hB_nn : 0 ≤ trkH3_B b N :=
      mul_nonneg (trkH3_a_pos (by omega : 2 ≤ N)).le (Real.exp_pos _).le
    have hGc_int : Integrable Gc
        (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) := by
      have hbound : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s),
          ‖Gc ω‖ ≤ (k : ℝ) * (trkH3_B b N * CY) := by
        filter_upwards [hχ_ae'] with ω hχ
        calc ‖Gc ω‖ ≤ ∑ i : Fin k,
              ‖inner ℝ (trkH3_m6_fluxC φ N E k Z' s hk ω i) (Y i (proj' ω))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i : Fin k,
              ‖trkH3_m6_fluxC φ N E k Z' s hk ω i‖ * ‖Y i (proj' ω)‖ :=
              Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
          _ ≤ ∑ _i : Fin k, trkH3_B b N * CY := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact mul_le_mul
                (trkH3Close_c_bound_of_chi (φ := φ) (m := m) (N := N) (b := b)
                  (M0 := M0) (T := T) (E := E) (Z := Z' ω) hsT hχ (Fin.castLE hk i))
                (hCY i _) (norm_nonneg _) hB_nn
          _ = (k : ℝ) * (trkH3_B b N * CY) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact Integrable.mono' (integrable_const ((k : ℝ) * (trkH3_B b N * CY)))
        hGc_meas.aestronglyMeasurable hbound
    have hGe_int : ∀ i : Fin k, Integrable (Ge i)
        (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) := by
      intro i
      have hbound : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s),
          ‖Ge i ω‖ ≤ (N : ℝ) ^ 8 * CY := by
        filter_upwards [hχ_ae'] with ω hχ
        calc ‖Ge i ω‖ = |Ge i ω| := (Real.norm_eq_abs _).symm
          _ ≤ ‖trkH3_m6_fluxExt φ N k Z' s hk ω i‖ * ‖Y i (proj' ω)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (N : ℝ) ^ 8 * CY :=
              mul_le_mul
                (trkH3Close_ext_bound_of_chi (φ := φ) (m := m) hφ hN (b := b)
                  (M0 := M0) (T := T) (E := E) (n := n) (k := k) hk hnhi
                  (Z := Z') (s := s) ω hsT hχ i)
                (hCY i _) (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg N) 8)
      exact Integrable.mono' (integrable_const ((N : ℝ) ^ 8 * CY))
        (hGe_meas i).aestronglyMeasurable hbound
    have hGsum_int : Integrable (fun ω => ∑ i : Fin k, Ge i ω)
        (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) :=
      integrable_finsetSum _ fun i _ => hGe_int i
    -- Pairing of `Jc` with the `c`-part.
    have hc_pair := hJc_pair' (fun i z => Y i z) hY_meas hYb
    have hc_pair' : (∫ z : Fin k → Phase, Avol z) =
        ∫ ω, Gc ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) := by
      exact hc_pair
    -- Pairing of each exterior component with `Ge i`.
    have he_pair_i : ∀ i : Fin k,
        (∫ z : Fin k → Phase, inner ℝ (Jext i z) (Y i z)) =
          ∫ ω, Ge i ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) := by
      intro i
      have h := (trkH3W_extProfile_pairing (φ := φ) (b := b) (M0 := M0) (mfun := mfun)
        hφ hT hm hκ hN hL0pos hrange hnlo hD hZ'sol hk hk1 hα hB ht hs i
        (hY_meas i) ⟨CY, hCY0, fun z => hCY i z⟩).2
      have hleft : (∫ z : Fin k → Phase, inner ℝ (Jext i z) (Y i z)) =
          ∫ z : Fin k → Phase, inner ℝ (trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun
            mfun fIn W Z' t s i z) (Y i z) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp [Jext]
        rw [trkH3M2_extProfile_congr_path (φ := φ) (m := m) (N := N) (b := b)
          (M0 := M0) (T := T) (E := E) (hk := hk) (hk1 := hk1) (α := α)
          (u := u) (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W)
          (Z₁ := Z') (Z₂ := Z) hT hs ht.2 hpath i z |>.symm, ← trkH3M2_extProfile_eq_W]
      rw [hleft]
      exact h
    -- Assemble the volume pairing.
    have hLHSsplit : (∫ z : Fin k → Phase,
        ∑ i : Fin k, inner ℝ (Jc i z + Jext i z) (Y i z)
          ∂(volume : Measure (Fin k → Phase))) =
        (∫ z : Fin k → Phase, Avol z) + ∫ z : Fin k → Phase, Bvol z := by
      have hpt : (fun z : Fin k → Phase =>
          ∑ i : Fin k, inner ℝ (Jc i z + Jext i z) (Y i z)) =
          fun z => Avol z + Bvol z := by
        funext z
        simp only [Avol, Bvol, inner_add_left, Finset.sum_add_distrib]
      rw [hpt, integral_add hAvol_int hBvol_int]
    have hBvol_eq_sum : (∫ z : Fin k → Phase, Bvol z) =
        ∑ i : Fin k, ∫ z : Fin k → Phase, inner ℝ (Jext i z) (Y i z) := by
      have hEq : Bvol = fun z => ∑ i : Fin k, inner ℝ (Jext i z) (Y i z) := rfl
      rw [hEq]
      exact integral_finsetSum _ fun i _ => hBvol_i i
    have hGsum_eq : (∑ i : Fin k, ∫ ω, Ge i ω
          ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s)) =
        ∫ ω, ∑ i : Fin k, Ge i ω
          ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) :=
      (integral_finsetSum _ fun i _ => hGe_int i).symm
    have hpair_muw : (∫ z : Fin k → Phase,
        ∑ i : Fin k, inner ℝ (Jc i z + Jext i z) (Y i z)
          ∂(volume : Measure (Fin k → Phase))) =
        ∫ ω, (Gc ω + ∑ i : Fin k, Ge i ω)
          ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) := by
      have hsumJ : (∑ i : Fin k, ∫ z : Fin k → Phase, inner ℝ (Jext i z) (Y i z)) =
          ∑ i : Fin k, ∫ ω, Ge i ω
            ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) :=
        Finset.sum_congr rfl fun i _ => he_pair_i i
      calc (∫ z : Fin k → Phase,
            ∑ i : Fin k, inner ℝ (Jc i z + Jext i z) (Y i z)
              ∂(volume : Measure (Fin k → Phase)))
          = (∫ z : Fin k → Phase, Avol z) + ∫ z : Fin k → Phase, Bvol z := hLHSsplit
        _ = (∫ ω, Gc ω
              ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s)) +
            ∑ i : Fin k, ∫ z : Fin k → Phase, inner ℝ (Jext i z) (Y i z) := by
              rw [hc_pair', hBvol_eq_sum]
        _ = (∫ ω, Gc ω
              ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s)) +
            ∑ i : Fin k, ∫ ω, Ge i ω
              ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) := by
              rw [hsumJ]
        _ = (∫ ω, Gc ω
              ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s)) +
            ∫ ω, ∑ i : Fin k, Ge i ω
              ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) := by
              rw [hGsum_eq]
        _ = ∫ ω, (Gc ω + ∑ i : Fin k, Ge i ω)
              ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) :=
              (integral_add hGc_int hGsum_int).symm
    have hsum_int_muw : Integrable (fun ω => Gc ω + ∑ i : Fin k, Ge i ω)
        (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z' t s) :=
      hGc_int.add hGsum_int
    rw [hpair_muw]
    have hconv := trkH3M_integral_muw (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (hk := hk) (α := α) (u := u)
      (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z')
      (t := t) (s := s) hwt_real' (fun ω => Gc ω + ∑ i : Fin k, Ge i ω)
    rw [hconv]
    have hfp := trkH3M_fluxPair_congr_path (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (hk := hk) (α := α) (u := u)
      (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z₁ := Z')
      (Z₂ := Z) hT hs ht.2 hpath ψ
    rw [← hfp]
    unfold trkH3_fluxPair
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    refine congrArg (fun r : ℝ =>
      trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z' t s ω * r) ?_
    dsimp only [Gc, Ge, proj']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold trkH3_m6_fluxC trkH3_m6_fluxExt
    rw [inner_add_left]
    dsimp only [Y]
    unfold trkH3_m6_proj
    rfl

end VPFPChaos.Tracking.H3Close
