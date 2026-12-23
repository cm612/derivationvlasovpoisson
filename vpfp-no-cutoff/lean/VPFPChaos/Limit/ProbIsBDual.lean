module

public import VPFPChaos.Limit.WeakCont

/-!
# The dual Duhamel identity for bounded periodic Borel tests

For a solution `h` of the linear Duhamel equation (`BSolution`, with `duhamel`) and a bounded
periodic Borel test function `g`, the identity
`∫_Ω h_t g = ∫_Ω f_in · P_t g + ∫_0^t Psi(g, h_s E_s, t-s) ds`
holds. This is `WeakCont.duhamel_identity` with `g` only Borel: the continuity of `g` was used
only through `Sfree_identity`, which is replaced here by `Sfree_pairing`.

Main declaration: `dual_h_borel`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

/-- **Dual Duhamel identity for the linear solution with Borel periodic tests.** For `t ∈ (0,T]`,
`∫_Ω h_t g = ∫_Ω f_in P_t g + ∫_0^t Psi(g, h_s E_s, t-s) ds`. -/
theorem dual_h_borel (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {E : ℝ → Pos → Pos} (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) {fIn : Phase → ℝ} (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) (hfin : normB G fIn < ⊤)
    {h : ℝ → Phase → ℝ} {Bd : ℝ} (hh : BSolution G T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h t z = duhamel σ fIn E h t z)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z)
    {C Cs : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    (hCsnn : 0 ≤ Cs)
    (hCs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (Cs * τ ^ (-(1 / 2 : ℝ))) * normB G g)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    ∫ z in G.domain, h t z * g z
      = (∫ z in G.domain, fIn z * Pfree σ t g z)
        + ∫ s in (0 : ℝ)..t, Psi G σ g (fun w => h s w • E s w.1) (t - s) := by
  have hT1 : T ≤ 1 := hT.2
  have hT0 : 0 < T := hT.1
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT0.le⟩ 0)
  have hFm : Measurable fun p : ℝ × Phase => (fun s w => h s w • E s w.1) p.1 p.2 :=
    hh.meas.smul (measurable_field_fst hE)
  have hFs_meas : ∀ s : ℝ, Measurable fun w : Phase => h s w • E s w.1 := fun s =>
    (measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas s).smul
      (measurable_E_slice hE s)
  have hFper : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase,
      (fun w => h s w • E s w.1) (z.1 + y, z.2) = (fun w => h s w • E s w.1) z := by
    intro s y hy z
    show h s (z.1 + y, z.2) • E s (z.1 + y) = h s z • E s z.1
    rw [hh.periodic s y hy z, hEper s y hy z.1]
  have hFB : ∀ s ∈ Icc (0 : ℝ) T, normB G (fun w => h s w • E s w.1) ≤ ENNReal.ofReal (M * Bd) := by
    intro s hs
    have hhs : Measurable (h s) := measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas s
    have hcM : ∀ w : Phase, ‖E s w.1‖ ≤ M := fun w => hM s hs w.1
    have hb := hh.bound s hs
    refine (normB_smul_le G hhs (measurable_E_slice hE s) hM0 hcM).trans ?_
    rw [ENNReal.ofReal_mul hM0]
    gcongr
  have hticc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have hhm : Measurable (h t) := measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas t
  have hhfin : normB G (h t) < ⊤ := lt_of_le_of_lt (hh.bound t hticc) ENNReal.ofReal_lt_top
  have hhi : Integrable (h t) (volume.restrict G.domain) := integrable_of_normB_lt G hhm hhfin
  have hI := I_swap G hCsnn hCs hFm hFper hT1 hFB hg hC0 hticc
  have hae : ∀ᵐ z ∂(volume.restrict G.domain),
      h t z * g z + (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z) * g z
        = Sfree σ t fIn z * g z := by
    filter_upwards [hdu t hticc] with z hz
    unfold duhamel at hz
    rw [hz]
    ring
  have hfinE : ∫⁻ z in G.domain, ‖fIn z‖ₑ < ⊤ :=
    lt_of_le_of_lt (lintegral_enorm_le_normB_gen G hf) hfin
  have hsum : ∫ z in G.domain, Sfree σ t fIn z * g z
      = (∫ z in G.domain, h t z * g z)
        + ∫ z in G.domain, (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z) * g z := by
    rw [← integral_add (integrable_mul_bdd_real hhi hg hC0) hI.1]
    exact integral_congr_ae (hae.mono fun z hz => hz.symm)
  have hSfree : ∫ z in G.domain, Sfree σ t fIn z * g z
      = ∫ z in G.domain, fIn z * Pfree σ t g z :=
    Sfree_pairing G hσ ht.1 hf hper hfinE hg hC0 hgper
  have hK : ∫ s in (0 : ℝ)..t, ∫ z in G.domain, SdivV σ (t - s) (fun w => h s w • E s w.1) z * g z
      = -∫ s in (0 : ℝ)..t, Psi G σ g (fun w => h s w • E s w.1) (t - s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_t : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hae_t] with s hs hsI
    rw [Set.uIoc_of_le ht.1.le] at hsI
    have hfinS : normB G (fun w => h s w • E s w.1) < ⊤ :=
      lt_of_le_of_lt (hFB s ⟨hsI.1.le, by linarith [hsI.2, ht.2]⟩) ENNReal.ofReal_lt_top
    exact Sdiv_pairing_Psi G hσ (hFs_meas s) (hFper s) hfinS hg hC0 hgper
      (sub_pos.mpr (lt_of_le_of_ne hsI.2 hs))
  have hIeq := hI.2
  linarith [hsum, hSfree, hIeq, hK]

end VPFPChaos
