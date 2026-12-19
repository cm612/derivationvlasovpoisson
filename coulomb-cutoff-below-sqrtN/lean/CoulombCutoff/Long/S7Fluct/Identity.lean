module

public import CoulombCutoff.Long.S7Fluct.Adjoint
public import CoulombCutoff.Long.S7Fluct.IdentityAux
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S5Consequences.FluctIdentity

/-!
# The derivative identity for the linearised fluctuation (rev3 §7)

Realises the second paragraph of the proof of Theorem 4 (rev3 L2208-2226; node B.7.2, R3.7.2):
for `ψ := ∇_v b_s`,
`√N d/ds ⟨𝒵_N(s), b_s⟩ = ∑_i (ψ(z_i)·ΔF_i - 𝓛_s b_s(x_i)) + N ∫ f_s 𝓛_s b_s dz
 = (1/N) ∑_{i<j} U^{K_ε}(z_i, z_j) + O(1)`,
where `U^Q` is the centred kernel obtained from `h^Q(z) = ψ(z)·E^Q(x) + L^Q(x)` (the projection in
the second variable of `(ψ(z) - ψ(z'))·Q(x - x')`) by subtracting `h^Q(z) + h^Q(z') - ∫ h^Q dμ_s`,
with `K, f_s` replaced by `Q, g_s` (`μ_s = g_s dz`, `g` the reference density of `eq:g`).

Lean form: the rev4 identity `fluct_derivative_identity` (A.S5.10, hard-wired to `maxCutoffKernel`
and `ε = N^{-51/100}`, data `IsShortDatum`) is not reused; the rev3 statement is for any cutoff
kernel of the class `eq:core` with `ε = N^{-β}`. The Stage A objects `UQ`, `hQ`, `fluctSum`,
`HasDNDerivAt`, `vGrad`, `IsAdjointEquation`, `AdjointC2b` are reused: the derivative `d` of
`s ↦ ∑_i (b_s(z_i(s)) - ∫ b_s dμ^f_s)` along the flow `Φ` (`√N ⟨𝒵_N(s), b_s⟩ = fluctSum f b s Z(s)`)
exists and `|d - N⁻¹ ∑_{i<j} U^{K_ε}_s(z_i, z_j)| ≤ C`.

Differs from the paper: the `O(1)` is `C` uniform in `N ≥ 2`, `s ∈ [0, T]`, `Z`, `b` with `C²_b`
bound `Λ` (the paper takes `‖φ‖_{C_b²} ≤ 1`, hence `Λ` depends on it; `C` depends on `Λ`); the
paper's field errors `O(N^{-1} + ε²)` per particle sum to `O(1)` because `N ε² ≤ 1` for `β ≥ 1/2`.

Proof: `d = fluctDerivLong` (C1, `hasDNDerivAt_fluctDerivLong`); the Hoeffding decomposition of
the pair sum against `μ_s = g_s dz` (`sum_inner_force_eq_pairs`, oddness of `K_ε`), the
projections `Π₂ h = ψ·E^{K_ε}_g + L^{K_ε}_g` and `∫ Π₂ h dμ_s = 2 ∫ ψ·E^{K_ε}_g dμ_s`
(`GoodRef.projSecond_hQ_vGrad`, `GoodRef.integral_adjointSourceQ_eq`), then
`d - N⁻¹ ∑_{i<j} U = ∑_i [ψ_i·(E^{K_ε}_g - E)(x_i) + (L^{K_ε}_g - 𝓛 b)(x_i)] - N⁻¹ ∑_i Π₂h(z_i)
 + N (∫ 𝓛 b dμ^f - ∫ L^{K_ε}_g dμ_s) + ∫ ψ·E^{K_ε}_g dμ_s`, each term `O(1 + N(N⁻¹ + ε²))`
(`cutoffField_ref_bounds`, the two source errors of `IdentityAux.lean`, `∫|ρ_g - ρ_f| ≲ N⁻¹`).

Main declarations: `fluct_derivative_identity_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **The derivative identity** (rev3 L2208-2226, R3.7.2; B.7.2). -/
theorem fluct_derivative_identity_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
      ∃ d : ℝ, HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z d ∧
        |d - (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
            UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) (vGrad b s) Kε (Z i) (Z j)| ≤ C := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hdata.sign
  obtain ⟨CE, CEg, hCE0, hCEg0, hE⟩ := cutoffField_ref_bounds ω T β c κ W n fin ϕ Cg hdata C₀
  obtain ⟨Ca, hCa⟩ := adjointSourceQ_ref_sub_le ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  obtain ⟨Cb, hCb⟩ := adjointSource_sub_cutoff_le_long ω hdata.sign T hdata.time_pos W n fin
    hdata.datum C₀ Λ
  obtain ⟨C0, hC00, hA0⟩ := adjointSource_abs_le_long ω hdata.sign T hdata.time_pos W n fin
    hdata.datum
  obtain ⟨Cs, Cd, Cρ, L, hset⟩ := refDensity_setup hdata
  set DA := |Ca| + |Cb| with hDA
  set CAg := C0 * |Λ| + 2 * DA with hCAg
  refine ⟨2 * (|Λ| * CE + DA) + (|Λ| * CEg + CAg) + (2 * DA + CAg * |Cd|) + |Λ| * CEg, ?_⟩
  intro f φ hS b hbe hbC N hN Kε hK Φ hΦ s hs Z
  refine ⟨fluctDerivLong ω f b Kε s Z, hasDNDerivAt_fluctDerivLong hdata.sign hdata.time_pos
    hdata.datum hS.solution hS.initial hbe hbC hΦ hs Z, ?_⟩
  have hsI : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hG, -, hdint, hdL1, -, hρfint, -⟩ := hset f φ hS N hN s hs
  have hΛ : 0 ≤ Λ := hbC.nonneg_of_mem hsI
  rw [abs_of_nonneg hΛ] at hCAg ⊢
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set ε := cutoffScale β N with hε
  set ψ := vGrad b s with hψ
  set μf := vlasovMeasure f s with hμf
  set μg := vlasovMeasure g s with hμg
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hε0 : 0 < ε := by rw [hε]; unfold cutoffScale; positivity
  have hNε : (N : ℝ) * ε ^ 2 ≤ 1 := natCast_mul_cutoffScale_sq_le hdata.beta_mem.1 hN1
  set δ := (N : ℝ)⁻¹ + ε ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hNδ : (N : ℝ) * δ ≤ 2 := by
    rw [hδ, mul_add, mul_inv_cancel₀ hNpos.ne']; linarith
  have hδ2 : δ ≤ 2 := by
    have h1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNr
    have h2 : ε ^ 2 ≤ 1 := by nlinarith
    linarith
  have hDA0 : 0 ≤ DA := by positivity
  have hψc : Continuous ψ := continuous_vGrad_of_contDiff_two (hbC.contDiff s hsI)
  have hψb : ∀ z, ‖ψ z‖ ≤ Λ := hbC.norm_vGrad_le_of_mem hsI
  have hKm : Measurable Kε := hK.continuous.measurable
  have hKb : ∀ x, ‖Kε x‖ ≤ (1 + |C₀|) * ε⁻¹ ^ 2 := cutoffKernel_norm_le hdata.sign hε0 hK
  have hKo : ∀ x, Kε (-x) = -Kε x := hK.odd
  have hgprob := hG.isProbabilityMeasure
  have hfprob : IsProbabilityMeasure μf :=
    isProbabilityMeasure_vlasovMeasure_of_nonneg (hS.solution.nonneg s)
      (hS.solution.integrable s)
      (vp_mass_eq_one_of_isLongDatum hω' hdata.datum hS.solution hS.initial s)
  set Eg : Pos → Pos := fun x => ∫ y, spatialDensity g s y • Kε (x - y) with hEgdef
  set Ag : Pos → ℝ := adjointSourceQ Kε g b s with hAgdef
  set Af : Pos → ℝ := adjointSource ω f b s with hAfdef
  set Ef : Pos → Pos := selfField ω f s with hEfdef
  -- pointwise bounds
  have hEgb : ∀ x, ‖Eg x‖ ≤ CEg := fun x => (hE f φ hS N hN Kε hK s hs x).1
  have hEd : ∀ x, ‖Eg x - Ef x‖ ≤ CE * δ := fun x => (hE f φ hS N hN Kε hK s hs x).2
  have hbabs : ∀ z, |b s z| ≤ Λ := fun z => by
    have := hbC.bound s hsI 0 (by norm_num) z
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hAfb : ∀ x, |Af x| ≤ C0 * Λ := fun x =>
    hA0 f hS.solution hS.initial s hsI b Λ Λ (hbC.isC2Bounded hsI) hbabs x
  have hAd : ∀ x, |Ag x - Af x| ≤ DA * δ := by
    intro x
    have h1 := hCa f φ hS b hbC N hN Kε hK s hs x
    have h2 := hCb f hS.solution hS.initial b hbC ε hε0 Kε hK s hsI x
    have h1' : |Ag x - adjointSourceQ Kε f b s x| ≤ |Ca| * (N : ℝ)⁻¹ :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have h2' : |adjointSourceQ Kε f b s x - Af x| ≤ |Cb| * ε ^ 2 :=
      h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have h3 := abs_sub_le (Ag x) (adjointSourceQ Kε f b s x) (Af x)
    have h4 : 0 ≤ |Ca| * ε ^ 2 := by positivity
    have h5 : 0 ≤ |Cb| * (N : ℝ)⁻¹ := by positivity
    have e : DA * δ = |Ca| * (N : ℝ)⁻¹ + |Cb| * ε ^ 2 + (|Ca| * ε ^ 2 + |Cb| * (N : ℝ)⁻¹) := by
      rw [hDA, hδ]; ring
    rw [e]
    linarith
  have hAgb : ∀ x, |Ag x| ≤ CAg := by
    intro x
    have h1 := hAd x
    have h2 := hAfb x
    have h3 : |Ag x| ≤ |Ag x - Af x| + |Af x| := by
      have := abs_add_le (Ag x - Af x) (Af x)
      rwa [sub_add_cancel] at this
    have h4 : DA * δ ≤ DA * 2 := mul_le_mul_of_nonneg_left hδ2 hDA0
    rw [hCAg]
    linarith
  have hCAg0 : 0 ≤ CAg := (abs_nonneg _).trans (hAgb 0)
  -- measurability and integrability
  have hEgm : StronglyMeasurable Eg := by
    have hm : StronglyMeasurable (fun p : Pos × Pos => spatialDensity g s p.2 • Kε (p.1 - p.2)) := by
      refine Measurable.stronglyMeasurable ?_
      exact (hG.measurable_rho.comp measurable_snd).smul
        (hKm.comp (measurable_fst.sub measurable_snd))
    exact hm.integral_prod_right' (ν := (volume : Measure Pos))
  have hAgm : StronglyMeasurable Ag :=
    stronglyMeasurable_adjointSourceQ hKm hψc hG.continuous_g
  have hAfm : StronglyMeasurable Af :=
    stronglyMeasurable_adjointSourceQ (Q := coulombKernel ω) (measurable_coulombKernel ω) hψc
      (hS.solution.continuous_slice s)
  have hIgi : Integrable (fun z : Phase => inner ℝ (ψ z) (Eg z.1)) μg := by
    refine Integrable.of_bound (hψc.aestronglyMeasurable.inner
      (hEgm.comp_measurable measurable_fst).aestronglyMeasurable) (Λ * CEg)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hEgb _) (norm_nonneg _) hΛ)
  have hJgi : Integrable (fun z : Phase => Ag z.1) μg :=
    Integrable.of_bound (hAgm.comp_measurable measurable_fst).aestronglyMeasurable CAg
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hAgb _)
  have hAfi : Integrable (fun z : Phase => Af z.1) μf :=
    Integrable.of_bound (hAfm.comp_measurable measurable_fst).aestronglyMeasurable (C0 * Λ)
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hAfb _)
  have hAgfi : Integrable (fun z : Phase => Ag z.1) μf :=
    Integrable.of_bound (hAgm.comp_measurable measurable_fst).aestronglyMeasurable CAg
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hAgb _)
  set Ig := ∫ z, inner ℝ (ψ z) (Eg z.1) ∂μg with hIg
  set Jf := ∫ z, Af z.1 ∂μf with hJf
  -- the projections
  have hproj : ∀ z, projSecond μg (hQ ψ Kε) z = inner ℝ (ψ z) (Eg z.1) + Ag z.1 :=
    fun z => hG.projSecond_hQ_vGrad hKm hKb hKo hψc hψb z
  have hFub : ∫ z, Ag z.1 ∂μg = Ig := hG.integral_adjointSourceQ_eq hKm hKb hψc hψb
  have hcint : ∫ w, projSecond μg (hQ ψ Kε) w ∂μg = 2 * Ig := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hproj), integral_add hIgi hJgi, hFub,
      two_mul]
  have hpairs := sum_inner_force_eq_pairs μg ψ hKo hN1 Z
  -- the identity
  set gP := projSecond μg (hQ ψ Kε) with hgP
  set S := ∑ i, ∑ j ∈ Finset.Ioi i, UQ μg ψ Kε (Z i) (Z j) with hSdef
  have e1 : fluctDerivLong ω f b Kε s Z = ∑ i, inner ℝ (ψ (Z i)) (particleForce Kε Z i) -
      ∑ i, inner ℝ (ψ (Z i)) (Ef (Z i).1) - ∑ i, Af (Z i).1 + N * Jf := by
    unfold fluctDerivLong
    simp only [inner_sub_right, Finset.sum_sub_distrib]
    rfl
  have e3 : ∑ i, gP (Z i) = ∑ i, inner ℝ (ψ (Z i)) (Eg (Z i).1) + ∑ i, Ag (Z i).1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hproj (Z i)
  set R1 := ∑ i, (inner ℝ (ψ (Z i)) (Eg (Z i).1 - Ef (Z i).1) + (Ag (Z i).1 - Af (Z i).1))
    with hR1
  have e4 : R1 = (∑ i, inner ℝ (ψ (Z i)) (Eg (Z i).1) - ∑ i, inner ℝ (ψ (Z i)) (Ef (Z i).1)) +
      (∑ i, Ag (Z i).1 - ∑ i, Af (Z i).1) := by
    simp only [hR1, inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have key : fluctDerivLong ω f b Kε s Z - (N : ℝ)⁻¹ * S =
      R1 - (N : ℝ)⁻¹ * ∑ i, gP (Z i) + N * (Jf - Ig) + Ig := by
    rw [e1, hpairs, hcint, e4, e3]
    field_simp
    ring
  -- the bounds
  have hR1b : |R1| ≤ N * ((Λ * CE + DA) * δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i : Fin N, |inner ℝ (ψ (Z i)) (Eg (Z i).1 - Ef (Z i).1) + (Ag (Z i).1 - Af (Z i).1)|
        ≤ (Λ * CE + DA) * δ := by
      intro i
      refine (abs_add_le _ _).trans ?_
      have h1 : |inner ℝ (ψ (Z i)) (Eg (Z i).1 - Ef (Z i).1)| ≤ Λ * (CE * δ) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb _) (hEd _) (norm_nonneg _) hΛ)
      have h2 := hAd (Z i).1
      nlinarith
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgb : ∀ z, |gP z| ≤ Λ * CEg + CAg := by
    intro z
    rw [hproj z]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hAgb _))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hEgb _) (norm_nonneg _) hΛ)
  have hgsum : |(N : ℝ)⁻¹ * ∑ i, gP (Z i)| ≤ Λ * CEg + CAg := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    have h1 : |∑ i, gP (Z i)| ≤ N * (Λ * CEg + CAg) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hgb (Z i)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (N : ℝ)⁻¹ * |∑ i, gP (Z i)| ≤ (N : ℝ)⁻¹ * (N * (Λ * CEg + CAg)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hNpos.le)
      _ = _ := by field_simp
  have hIgb : |Ig| ≤ Λ * CEg := by
    rw [hIg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hEgb _) (norm_nonneg _) hΛ)
  have hJ1 : |Jf - ∫ z, Ag z.1 ∂μf| ≤ DA * δ := by
    rw [hJf, ← integral_sub hAfi hAgfi, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hAd _
  have hAgb' : ∀ x, ‖Ag x‖ ≤ CAg := fun x => by rw [Real.norm_eq_abs]; exact hAgb x
  have hJ2 : |∫ z, Ag z.1 ∂μf - ∫ z, Ag z.1 ∂μg| ≤ CAg * (|Cd| * (N : ℝ)⁻¹) := by
    rw [hμf, hμg, integral_vlasovMeasure_fst_smul (hS.solution.nonneg s)
      (hS.solution.continuous_slice s) (hS.solution.integrable s) hAgm hAgb',
      integral_vlasovMeasure_fst_smul (fun z => (hG.pos z).le) hG.continuous_g hG.integrable hAgm
      hAgb']
    simp only [smul_eq_mul]
    have hi1 : Integrable (fun x => spatialDensity f s x * Ag x) :=
      (hρfint.norm.mul_const CAg).mono'
        (hρfint.aestronglyMeasurable.mul hAgm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hAgb' x) (norm_nonneg _))
    have hi2 : Integrable (fun x => spatialDensity g s x * Ag x) :=
      (hG.integrable_rho.norm.mul_const CAg).mono'
        (hG.integrable_rho.aestronglyMeasurable.mul hAgm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hAgb' x) (norm_nonneg _))
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    have hb : ∀ x, ‖spatialDensity f s x * Ag x - spatialDensity g s x * Ag x‖ ≤
        |spatialDensity g s x - spatialDensity f s x| * CAg := fun x => by
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hAgb x) (abs_nonneg _)
    refine (norm_integral_le_of_norm_le (hdint.abs.mul_const CAg)
      (Filter.Eventually.of_forall hb)).trans ?_
    rw [integral_mul_const]
    have h1 : ∫ x, |spatialDensity g s x - spatialDensity f s x| ≤ |Cd| * (N : ℝ)⁻¹ :=
      hdL1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    nlinarith
  have hJ : |(N : ℝ) * (Jf - Ig)| ≤ 2 * DA + CAg * |Cd| := by
    rw [← hFub, abs_mul, abs_of_pos hNpos]
    have h1 : |Jf - ∫ z, Ag z.1 ∂μg| ≤ DA * δ + CAg * (|Cd| * (N : ℝ)⁻¹) := by
      have := abs_sub_le Jf (∫ z, Ag z.1 ∂μf) (∫ z, Ag z.1 ∂μg)
      linarith
    calc (N : ℝ) * |Jf - ∫ z, Ag z.1 ∂μg| ≤ N * (DA * δ + CAg * (|Cd| * (N : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left h1 hNpos.le
      _ = DA * (N * δ) + CAg * |Cd| * ((N : ℝ) * (N : ℝ)⁻¹) := by ring
      _ = DA * (N * δ) + CAg * |Cd| := by rw [mul_inv_cancel₀ hNpos.ne', mul_one]
      _ ≤ DA * 2 + CAg * |Cd| := by linarith [mul_le_mul_of_nonneg_left hNδ hDA0]
      _ = 2 * DA + CAg * |Cd| := by ring
  rw [key]
  have hR1' : |R1| ≤ 2 * (Λ * CE + DA) := by
    have h0 : 0 ≤ Λ * CE + DA := by positivity
    calc |R1| ≤ N * ((Λ * CE + DA) * δ) := hR1b
      _ = (Λ * CE + DA) * (N * δ) := by ring
      _ ≤ (Λ * CE + DA) * 2 := mul_le_mul_of_nonneg_left hNδ h0
      _ = 2 * (Λ * CE + DA) := by ring
  have h4 := abs_add_le (R1 - (N : ℝ)⁻¹ * ∑ i, gP (Z i) + N * (Jf - Ig)) Ig
  have h5 := abs_add_le (R1 - (N : ℝ)⁻¹ * ∑ i, gP (Z i)) (N * (Jf - Ig))
  have h6 := abs_sub R1 ((N : ℝ)⁻¹ * ∑ i, gP (Z i))
  linarith

end CoulombCutoff
