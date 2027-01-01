module

public import VPFPChaos.Tracking.H3.FluxVector
public import VPFPChaos.Tracking.Support.SupportProjectionClosed
public import VPFPChaos.Tracking.H3.FluxTestField

/-!
# M6: canonical H3 flux representative from marginal densities

This file applies the abstract Radon--Nikodym construction to the concrete
flux vector `c_i + N⁻¹ ∑_{j>k} A_ij` of the H3 interface.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.M6
open VPFPChaos.Tracking.Support

/-- The weighted marginal measure `h_k(s)` of the H3 interface, written as a
`withDensity` measure on `Config n × Noise n` before the projection. -/
noncomputable def trkH3_m6_μw (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    Measure (Config n × Noise n) :=
  (sampleLaw n fIn W).withDensity (fun ω =>
    ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))

/-- The map from samples to the first `k` phases at time `s`. -/
noncomputable def trkH3_m6_proj (n k : ℕ) (hk : k ≤ n)
    (Z : Config n × Noise n → ℝ → Config n) (s : ℝ) :
    (Config n × Noise n) → (Fin k → Phase) :=
  fun ω i => Z ω s (Fin.castLE hk i)

/-- The `i`-th `c`-component of the H3 flux at time `s`. -/
noncomputable def trkH3_m6_fluxC (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (Z : Config n × Noise n → ℝ → Config n) (s : ℝ) (hk : k ≤ n)
    (ω : Config n × Noise n) (i : Fin k) : Pos :=
  trkH3_c φ (trkH3_a N) N E (Z ω) s (Fin.castLE hk i)

/-- The exterior `A`-sum of the H3 flux at time `s`. -/
noncomputable def trkH3_m6_fluxExt (φ : Pos → ℝ) (N : ℕ)
    {n : ℕ} (k : ℕ) (Z : Config n × Noise n → ℝ → Config n) (s : ℝ)
    (hk : k ≤ n) (ω : Config n × Noise n) (i : Fin k) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
    trkH3_A φ (trkH3_a N)
      ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0

/-- The total H3 flux vector at time `s`. -/
noncomputable def trkH3_m6_fluxVec (φ : Pos → ℝ) (N : ℕ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (Z : Config n × Noise n → ℝ → Config n) (s : ℝ)
    (hk : k ≤ n) (ω : Config n × Noise n) (i : Fin k) : Pos :=
  trkH3_m6_fluxC φ N E k Z s hk ω i + trkH3_m6_fluxExt φ N k Z s hk ω i

/-- The scalar function appearing in `trkH3_weight` is nonnegative. -/
lemma trkH3_m6_weight_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ω : Config n × Noise n) :
    0 ≤ trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω := by
  unfold trkH3_weight trkH3_chi
  split_ifs with h
  · rw [one_mul]
    exact (Real.exp_pos _).le
  · simp

/-- The `withDensity` weighted measure has total mass equal to the sample integral. -/
lemma trkH3_m6_μw_apply_univ (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s Set.univ =
      ∫⁻ ω, ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        ∂(sampleLaw n fIn W) := by
  unfold trkH3_m6_μw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **Canonical H3 flux representative**, conditional on absolute continuity of
the weighted marginal at time `s` and boundedness of the two flux pieces on the
stopped event.  Returns the `c`-part and exterior `A`-part densities together
with exact pairings and the pointwise `c`-bound `B h_k`. -/
theorem trkH3_m6_fluxRep_of_density
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} (k : ℕ) (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hφ : trkH3_Mollifier φ) (hN : 2 ≤ N)
    (hweight_fin : (∫⁻ ω, ENNReal.ofReal
        (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        ∂(sampleLaw n fIn W)) ≠ ⊤)
    (hproj_meas : Measurable (trkH3_m6_proj n k hk Z s))
    (hdens : trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s =
      (volume : Measure (Fin k → Phase)).withDensity
        (fun z => ENNReal.ofReal
          (trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z)))
    (hc_meas : ∀ (i : Fin k) (r : Fin 3),
      Measurable (fun ω => (trkH3_m6_fluxC φ N E k Z s hk ω i).ofLp r))
    (hext_meas : ∀ (i : Fin k) (r : Fin 3),
      Measurable (fun ω => (trkH3_m6_fluxExt φ N k Z s hk ω i).ofLp r))
    (hB_nn : 0 ≤ trkH3_B b N)
    (hc_bound : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s),
      ∀ i : Fin k, ‖trkH3_m6_fluxC φ N E k Z s hk ω i‖ ≤ trkH3_B b N)
    {Mext : ℝ} (hMext_nn : 0 ≤ Mext)
    (hext_bound : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s),
      ∀ i : Fin k, ‖trkH3_m6_fluxExt φ N k Z s hk ω i‖ ≤ Mext) :
    ∃ (Jc Jext : Fin k → (Fin k → Phase) → Pos),
      (∀ i, Measurable (Jc i)) ∧
      (∀ i, Measurable (Jext i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
          ‖Jc i z‖ ≤ trkH3_B b N *
            trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
          ‖Jext i z‖ ≤ Mext *
            trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ (Y : Fin k → (Fin k → Phase) → Pos),
        (∀ i, Measurable (Y i)) →
        (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
        ∫ z, ∑ i, inner ℝ (Jc i z + Jext i z) (Y i z)
            ∂(volume : Measure (Fin k → Phase)) =
          ∫ ω, ∑ i, inner ℝ (trkH3_m6_fluxVec φ N E k Z s hk ω i)
            (Y i (trkH3_m6_proj n k hk Z s ω))
            ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)) := by
  classical
  haveI : SigmaFinite (volume : Measure (Fin k → Phase)) := by
    haveI hPh : SigmaFinite (volume : Measure Phase) := by
      change SigmaFinite ((volume : Measure Pos).prod (volume : Measure Pos))
      infer_instance
    infer_instance
  have hμfin : trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s Set.univ < ⊤ := by
    rw [trkH3_m6_μw_apply_univ]
    exact lt_top_iff_ne_top.mpr hweight_fin
  haveI : IsFiniteMeasure (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) :=
    ⟨hμfin⟩
  let hd : (Fin k → Phase) → ℝ :=
    trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  have hd_nn : ∀ z, 0 ≤ hd z := fun z =>
    trkSupport_trkH3_hdens_nonneg φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z
  have hd_meas : Measurable hd :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  have hdens' : (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s).map
      (trkH3_m6_proj n k hk Z s) =
      (volume : Measure (Fin k → Phase)).withDensity (fun z => ENNReal.ofReal (hd z)) := by
    rw [show trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s =
        (sampleLaw n fIn W).withDensity (fun ω =>
          ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)) from rfl,
      show trkH3_m6_proj n k hk Z s =
        (fun ω i => Z ω s (Fin.castLE hk i)) from rfl]
    simpa [hd, trkH3_hk] using hdens
  obtain ⟨Jc, hJc_meas, hJc_bound, hJc_pair⟩ :=
    trkH3_flux_vector_density_exists (μ := trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
      (φ := trkH3_m6_proj n k hk Z s) hproj_meas hd_nn hd_meas hdens'
      (F := fun ω i => trkH3_m6_fluxC φ N E k Z s hk ω i) hc_meas hB_nn hc_bound
  obtain ⟨Jext, hJext_meas, hJext_bound, hJext_pair⟩ :=
    trkH3_flux_vector_density_exists (μ := trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
      (φ := trkH3_m6_proj n k hk Z s) hproj_meas hd_nn hd_meas hdens'
      (F := fun ω i => trkH3_m6_fluxExt φ N k Z s hk ω i) hext_meas hMext_nn hext_bound
  have hhd_int : Integrable hd (volume : Measure (Fin k → Phase)) :=
    (trkH3_flux_density_integrable_and_fin hproj_meas hd_nn hd_meas hdens').2
  have hpair : ∀ (Y : Fin k → (Fin k → Phase) → Pos),
      (∀ i, Measurable (Y i)) →
      (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
      ∫ z, ∑ i, inner ℝ (Jc i z + Jext i z) (Y i z)
          ∂(volume : Measure (Fin k → Phase)) =
        ∫ ω, ∑ i, inner ℝ (trkH3_m6_fluxVec φ N E k Z s hk ω i)
          (Y i (trkH3_m6_proj n k hk Z s ω))
          ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
    intro Y hY_meas hY_bd
    obtain ⟨CY, hCY0, hCY⟩ := hY_bd
    have hJcSum : Integrable (fun z : Fin k → Phase =>
        ∑ i, inner ℝ (Jc i z) (Y i z)) (volume : Measure (Fin k → Phase)) :=
      trkH3_flux_integrable_inner_sum_of_bound hJc_meas hY_meas hhd_int hd_nn hB_nn hCY0 hJc_bound hCY
    have hJextSum : Integrable (fun z : Fin k → Phase =>
        ∑ i, inner ℝ (Jext i z) (Y i z)) (volume : Measure (Fin k → Phase)) :=
      trkH3_flux_integrable_inner_sum_of_bound hJext_meas hY_meas hhd_int hd_nn hMext_nn hCY0
        hJext_bound hCY
    have hJsum : Integrable (fun z : Fin k → Phase =>
        ∑ i, inner ℝ (Jc i z + Jext i z) (Y i z))
        (volume : Measure (Fin k → Phase)) := by
      have heq : (fun z : Fin k → Phase => ∑ i, inner ℝ (Jc i z + Jext i z) (Y i z)) =
          fun z => (∑ i, inner ℝ (Jc i z) (Y i z)) + ∑ i, inner ℝ (Jext i z) (Y i z) := by
        funext z
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_add_left]
      rw [heq]
      exact hJcSum.add hJextSum
    -- integrability of the two pushforward right-hand sides
    have hFc_meas_map : ∀ i : Fin k, Measurable (fun ω =>
        trkH3_m6_fluxC φ N E k Z s hk ω i) := by
      intro i
      have hpi : Measurable (fun ω => fun r : Fin 3 =>
          (trkH3_m6_fluxC φ N E k Z s hk ω i).ofLp r) :=
        measurable_pi_iff.2 fun r => hc_meas i r
      exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp hpi
    have hFe_meas_map : ∀ i : Fin k, Measurable (fun ω =>
        trkH3_m6_fluxExt φ N k Z s hk ω i) := by
      intro i
      have hpi : Measurable (fun ω => fun r : Fin 3 =>
          (trkH3_m6_fluxExt φ N k Z s hk ω i).ofLp r) :=
        measurable_pi_iff.2 fun r => hext_meas i r
      exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp hpi
    have hμfin' : IsFiniteMeasure (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) :=
      inferInstance
    have hintTerm : ∀ (F : Fin k → Config n × Noise n → Pos), (∀ i, Measurable (F i)) →
        {K : ℝ} → 0 ≤ K →
        (∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s),
          ∀ i, ‖F i ω‖ ≤ K) →
        Integrable (fun ω => ∑ i, inner ℝ (F i ω)
          (Y i (trkH3_m6_proj n k hk Z s ω)))
          (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
      intro F hFm K hK hFb
      have hterm : ∀ i : Fin k, Integrable (fun ω => inner ℝ (F i ω)
          (Y i (trkH3_m6_proj n k hk Z s ω)))
          (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
        intro i
        have hmeas : Measurable (fun ω => inner ℝ (F i ω)
            (Y i (trkH3_m6_proj n k hk Z s ω))) :=
          continuous_inner.measurable.comp ((hFm i).prodMk ((hY_meas i).comp hproj_meas))
        refine Integrable.mono' (integrable_const (K * CY)) hmeas.aestronglyMeasurable ?_
        filter_upwards [hFb] with ω hω
        rw [Real.norm_eq_abs]
        calc |inner ℝ (F i ω) (Y i (trkH3_m6_proj n k hk Z s ω))|
            ≤ ‖F i ω‖ * ‖Y i (trkH3_m6_proj n k hk Z s ω)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ K * CY := mul_le_mul (hω i) (hCY i _) (norm_nonneg _) hK
      exact integrable_finsetSum Finset.univ (fun i _ => hterm i)
    have hFcInt : Integrable (fun ω => ∑ i, inner ℝ
        (trkH3_m6_fluxC φ N E k Z s hk ω i)
        (Y i (trkH3_m6_proj n k hk Z s ω)))
        (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) :=
      hintTerm (fun i ω => trkH3_m6_fluxC φ N E k Z s hk ω i) hFc_meas_map hB_nn hc_bound
    have hFeInt : Integrable (fun ω => ∑ i, inner ℝ
        (trkH3_m6_fluxExt φ N k Z s hk ω i)
        (Y i (trkH3_m6_proj n k hk Z s ω)))
        (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) :=
      hintTerm (fun i ω => trkH3_m6_fluxExt φ N k Z s hk ω i) hFe_meas_map hMext_nn hext_bound
    have hpointL : ∀ z : Fin k → Phase, ∑ i, inner ℝ (Jc i z + Jext i z) (Y i z) =
        (∑ i, inner ℝ (Jc i z) (Y i z)) + ∑ i, inner ℝ (Jext i z) (Y i z) := by
      intro z
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => inner_add_left _ _ _
    have hpointR : ∀ ω : Config n × Noise n,
        ∑ i, inner ℝ (trkH3_m6_fluxVec φ N E k Z s hk ω i)
          (Y i (trkH3_m6_proj n k hk Z s ω)) =
        (∑ i, inner ℝ (trkH3_m6_fluxC φ N E k Z s hk ω i)
          (Y i (trkH3_m6_proj n k hk Z s ω))) +
        ∑ i, inner ℝ (trkH3_m6_fluxExt φ N k Z s hk ω i)
          (Y i (trkH3_m6_proj n k hk Z s ω)) := by
      intro ω
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        unfold trkH3_m6_fluxVec
        rw [inner_add_left]
    calc ∫ z, ∑ i, inner ℝ (Jc i z + Jext i z) (Y i z)
          ∂(volume : Measure (Fin k → Phase))
        = ∫ z, ((∑ i, inner ℝ (Jc i z) (Y i z)) +
            ∑ i, inner ℝ (Jext i z) (Y i z)) ∂(volume : Measure (Fin k → Phase)) := by
          exact integral_congr_ae (Filter.Eventually.of_forall hpointL)
      _ = (∫ z, ∑ i, inner ℝ (Jc i z) (Y i z) ∂(volume : Measure (Fin k → Phase))) +
            ∫ z, ∑ i, inner ℝ (Jext i z) (Y i z) ∂(volume : Measure (Fin k → Phase)) :=
          integral_add hJcSum hJextSum
      _ = (∫ ω, ∑ i, inner ℝ (trkH3_m6_fluxC φ N E k Z s hk ω i)
            (Y i (trkH3_m6_proj n k hk Z s ω))
            ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)) +
          ∫ ω, ∑ i, inner ℝ (trkH3_m6_fluxExt φ N k Z s hk ω i)
            (Y i (trkH3_m6_proj n k hk Z s ω))
            ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
          rw [hJc_pair Y hY_meas ⟨CY, hCY0, hCY⟩,
            hJext_pair Y hY_meas ⟨CY, hCY0, hCY⟩]
      _ = ∫ ω, ((∑ i, inner ℝ (trkH3_m6_fluxC φ N E k Z s hk ω i)
            (Y i (trkH3_m6_proj n k hk Z s ω))) +
          ∑ i, inner ℝ (trkH3_m6_fluxExt φ N k Z s hk ω i)
            (Y i (trkH3_m6_proj n k hk Z s ω)))
            ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) :=
          (integral_add hFcInt hFeInt).symm
      _ = ∫ ω, ∑ i, inner ℝ (trkH3_m6_fluxVec φ N E k Z s hk ω i)
            (Y i (trkH3_m6_proj n k hk Z s ω))
            ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
          exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hpointR ω).symm)
  exact ⟨Jc, Jext, hJc_meas, hJext_meas, hJc_bound, hJext_bound, hpair⟩

/-- **Pairing form of the canonical H3 flux representative** at a fixed time `s`:
under the same density/boundedness hypotheses, the representative satisfies the
velocity-gradient pairing of `trkH3_Jrepr`, with the weight converted from the
`withDensity` measure back to `sampleLaw`. -/
theorem trkH3_m6_Jrepr_of_density
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} (k : ℕ) (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hφ : trkH3_Mollifier φ) (hN : 2 ≤ N)
    (hweight_fin : (∫⁻ ω, ENNReal.ofReal
        (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        ∂(sampleLaw n fIn W)) ≠ ⊤)
    (hweight_meas : Measurable (fun ω =>
        ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)))
    (hproj_meas : Measurable (trkH3_m6_proj n k hk Z s))
    (hdens : trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s =
      (volume : Measure (Fin k → Phase)).withDensity
        (fun z => ENNReal.ofReal
          (trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z)))
    (hc_meas : ∀ (i : Fin k) (r : Fin 3),
      Measurable (fun ω => (trkH3_m6_fluxC φ N E k Z s hk ω i).ofLp r))
    (hext_meas : ∀ (i : Fin k) (r : Fin 3),
      Measurable (fun ω => (trkH3_m6_fluxExt φ N k Z s hk ω i).ofLp r))
    (hB_nn : 0 ≤ trkH3_B b N)
    (hc_bound : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s),
      ∀ i : Fin k, ‖trkH3_m6_fluxC φ N E k Z s hk ω i‖ ≤ trkH3_B b N)
    {Mext : ℝ} (hMext_nn : 0 ≤ Mext)
    (hext_bound : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s),
      ∀ i : Fin k, ‖trkH3_m6_fluxExt φ N k Z s hk ω i‖ ≤ Mext) :
    ∃ (Jc Jext : Fin k → (Fin k → Phase) → Pos),
      (∀ i, Measurable (Jc i)) ∧
      (∀ i, Measurable (Jext i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
          ‖Jc i z‖ ≤ trkH3_B b N *
            trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
          ‖Jext i z‖ ≤ Mext *
            trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∫ z, ∑ i, inner ℝ (Jc i z + Jext i z)
            (gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2)
            ∂(volume : Measure (Fin k → Phase))) =
          trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ) := by
  classical
  obtain ⟨Jc, Jext, hJc_meas, hJext_meas, hJc_bound, hJext_bound, hpair⟩ :=
    trkH3_m6_fluxRep_of_density (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
      (T := T) (E := E) (n := n) k hk (α := α) (u := u) (Gfun := Gfun)
      (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (t := t) (s := s)
      hφ hN hweight_fin hproj_meas hdens hc_meas hext_meas hB_nn hc_bound
      hMext_nn hext_bound
  refine ⟨Jc, Jext, hJc_meas, hJext_meas, hJc_bound, hJext_bound, ?_⟩
  intro ψ hψ hcs
  let Yfield : Fin k → (Fin k → Phase) → Pos := fun i z =>
    gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2
  have hY_meas : ∀ i, Measurable (Yfield i) := fun i =>
    trkH3_m6_slice_grad_measurable hψ i
  obtain ⟨CY, hCY0, hCY⟩ := trkH3_m6_slice_grad_bound hψ hcs
  have hpair_applied := hpair Yfield hY_meas ⟨CY, hCY0, hCY⟩
  let g : Config n × Noise n → ℝ := fun ω =>
    ∑ i, inner ℝ (trkH3_m6_fluxVec φ N E k Z s hk ω i)
      (Yfield i (trkH3_m6_proj n k hk Z s ω))
  have hweight_nn : ∀ ω, 0 ≤ trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω :=
    fun ω => trkH3_m6_weight_nonneg φ m N b M0 T E k hk α u Gfun mfun Z t s ω
  have hμ_eq : (∫ ω, g ω
      ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)) =
      ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω * g ω
        ∂(sampleLaw n fIn W) := by
    unfold trkH3_m6_μw
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun ω => ENNReal.ofReal
        (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))
      hweight_meas (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change (ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)).toReal • g ω =
      trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω * g ω
    rw [ENNReal.toReal_ofReal (hweight_nn ω), smul_eq_mul]
  have hfluxPair_eq : (∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
        g ω ∂(sampleLaw n fIn W)) =
      trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ := by
    unfold trkH3_fluxPair
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    rfl
  calc ∫ z, ∑ i, inner ℝ (Jc i z + Jext i z)
        (gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2)
        ∂(volume : Measure (Fin k → Phase))
      = ∫ ω, g ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) :=
        hpair_applied
    _ = ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω * g ω
        ∂(sampleLaw n fIn W) := hμ_eq
    _ = trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ := hfluxPair_eq

end VPFPChaos.Tracking.H3
