module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp1Aux
public import RieszChaos.ProofsB.ZeroSub.Zsp7Aux
public import RieszChaos.ProofsB.Zero.ZerTVMain

/-! # L7 `zsp_7_self`: the score-field average is small in `L¹(G_s)`, uniformly in `s` -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- L7. Model: `ProcessSelf.varSup_process_self`, `zsb_score_moment`. -/
theorem zsp_7_self (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ processTimeInterval T,
      Measurable (zspSelf (N := N) α (F N) s) ∧
      (∫⁻ z : Config N, ENNReal.ofReal |zspSelf α (F N) s z| ∂productLaw (F N) s N) ≤
        ENNReal.ofReal ε := by
  obtain ⟨Cψ, hCψ0, hψ⟩ := H.score (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Cf, hCf0, hfield⟩ := H.field
  obtain ⟨Cd, hCd0, hdrv⟩ := H.deriv 1 one_pos (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨c, hc, hw⟩ := zsp1_weight (T := T) (F := F)
    (fun N hN t ht => H.meas N t ht) (fun N hN t ht z => (H.trans N hN).positive t ht z)
    H.decay (1 / 4) (by norm_num) (by norm_num)
  set M : ℝ := (Cf * Cψ) ^ 2 * c.toReal with hM
  obtain ⟨N0, hN0⟩ := exists_nat_ge (M / ε ^ 2)
  filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNM : M / ε ^ 2 ≤ N := hN0.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hN))
  intro s hs
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans (by linarith [hf.hT])⟩
  have hpos : ∀ z, 0 < F N s z := fun z => (H.trans N hN1).positive s hsP z
  have hC1 : ContDiff ℝ 1 (F N s) := (H.smooth N s hsP).of_le (by exact_mod_cast le_top)
  have hFm : Measurable (F N s) := hC1.continuous.measurable
  have hcD : Continuous (fderiv ℝ (F N s)) := hC1.continuous_fderiv one_ne_zero
  haveI : IsProbabilityMeasure (oneParticleMeasure (F N s)) :=
    zer_oneParticle_isProb _ (H.prob N s hsP)
  have hPL : productLaw (F N) s N = Measure.pi (fun _ : Fin N => oneParticleMeasure (F N s)) := rfl
  -- the observable and its basic properties
  let a : Phase → ℝ := fun z => ⟪velocityScore (F N) s z, rieszField α (F N) s (position z)⟫_ℝ
  have ham : Measurable a :=
    (H.score_meas N hN1 s hsP).inner ((H.field_meas N hN1 s hsP).comp measurable_fst)
  have hGb : ∀ x, ‖rieszField α (F N) s x‖ ≤ Cf := fun x => (hfield N hN1 s hsP x).1
  have hab : ∀ z, |a z| ≤ Cf * (Cψ * F N s z ^ (-(1 / 8 : ℝ))) := by
    intro z
    have h1 : ‖velocityScore (F N) s z‖ ≤ Cψ * F N s z ^ (-(1 / 8 : ℝ)) :=
      (hψ N hN1 s hsP).1 z
    have h2 := hGb (position z)
    calc |a z| ≤ ‖velocityScore (F N) s z‖ * ‖rieszField α (F N) s (position z)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (Cψ * F N s z ^ (-(1 / 8 : ℝ))) * Cf := mul_le_mul h1 h2 (norm_nonneg _)
          (mul_nonneg hCψ0 (Real.rpow_nonneg (hpos z).le _))
      _ = Cf * (Cψ * F N s z ^ (-(1 / 8 : ℝ))) := by ring
  set K : ℝ := (Cf * Cψ) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  let g : Phase → ℝ := fun z => K * F N s z ^ (-(1 / 4 : ℝ))
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg hK0 (Real.rpow_nonneg (hpos z).le _)
  have hgm : Measurable g := measurable_const.mul (hFm.pow_const _)
  have hsq : ∀ z, a z ^ 2 ≤ g z := by
    intro z
    have h1 := hab z
    have h2 : a z ^ 2 ≤ (Cf * (Cψ * F N s z ^ (-(1 / 8 : ℝ)))) ^ 2 := by
      rw [← sq_abs (a z)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (F N s z ^ (-(1 / 8 : ℝ))) ^ 2 = F N s z ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos z).le]
      norm_num
    calc a z ^ 2 ≤ (Cf * (Cψ * F N s z ^ (-(1 / 8 : ℝ)))) ^ 2 := h2
      _ = K * F N s z ^ (-(1 / 4 : ℝ)) := by rw [hK, ← h3]; ring
      _ = g z := rfl
  -- integrability of the majorant under the one-particle law
  have hwμ : ∫⁻ z, ENNReal.ofReal (F N s z ^ (-(1 / 4 : ℝ))) ∂(oneParticleMeasure (F N s)) ≤ c :=
    (hw N hN1 s hsP).1
  have hgint : Integrable g (oneParticleMeasure (F N s)) := by
    refine zsp7_integrable_of_lintegral hgm hg0 ?_
    have hEq : ∀ z, ENNReal.ofReal (g z) = ENNReal.ofReal K * ENNReal.ofReal (F N s z ^ (-(1 / 4 : ℝ))) :=
      fun z => ENNReal.ofReal_mul hK0
    simp only [hEq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hwμ hc)
  have hmem : MemLp a 2 (oneParticleMeasure (F N s)) := by
    refine (memLp_two_iff_integrable_sq ham.aestronglyMeasurable).2 ?_
    refine Integrable.mono' hgint (ham.pow_const 2).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq z
  -- centring of the score
  have hint : Integrable (F N s) := (H.prob N s hsP).2.1
  have hint34 : Integrable (fun z => F N s z ^ (1 - 1 / 4 : ℝ)) := by
    have hrw : ∀ z, F N s z ^ (1 - 1 / 4 : ℝ) = F N s z * F N s z ^ (-(1 / 4 : ℝ)) := by
      intro z
      rw [show (1 - 1 / 4 : ℝ) = -(1 / 4) + 1 by norm_num, Real.rpow_add (hpos z), Real.rpow_one,
        mul_comm]
    refine zsp7_integrable_of_lintegral (hFm.pow_const _)
      (fun z => Real.rpow_nonneg (hpos z).le _) ?_
    have hEq : ∀ z, ENNReal.ofReal (F N s z ^ (1 - 1 / 4 : ℝ)) =
        ENNReal.ofReal (F N s z) * ENNReal.ofReal (F N s z ^ (-(1 / 4 : ℝ))) := by
      intro z
      rw [hrw z, ENNReal.ofReal_mul (hpos z).le]
    have hdens : ∫⁻ z, ENNReal.ofReal (F N s z) * ENNReal.ofReal (F N s z ^ (-(1 / 4 : ℝ)))
        ∂(volume : Measure Phase) =
        ∫⁻ z, ENNReal.ofReal (F N s z ^ (-(1 / 4 : ℝ))) ∂(oneParticleMeasure (F N s)) := by
      unfold oneParticleMeasure
      rw [lintegral_withDensity_eq_lintegral_mul _ hFm.ennreal_ofReal
        ((hFm.pow_const _).ennreal_ofReal)]
      refine lintegral_congr fun z => ?_
      simp only [Pi.mul_apply]
    simp only [hEq]
    rw [hdens]
    exact lt_of_le_of_lt hwμ hc
  have hfd : Integrable (fun z => ‖fderiv ℝ (F N s) z‖) := by
    refine Integrable.mono' (hint34.const_mul Cd) (continuous_norm.comp hcD).measurable.aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    have hb := (hdrv N hN1 s hsP z).1
    rw [norm_iteratedFDeriv_one] at hb
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hb
  have hmean : ∫ z, a z ∂(oneParticleMeasure (F N s)) = 0 :=
    zsp7_centre hC1 hpos hint hfd (H.field_meas N hN1 s hsP) hCf0 hGb
  -- second moment and its uniform bound
  have hsecond : ∫ z, a z ^ 2 ∂(oneParticleMeasure (F N s)) ≤ M := by
    have h1 : ∫ z, a z ^ 2 ∂(oneParticleMeasure (F N s)) ≤ ∫ z, g z ∂(oneParticleMeasure (F N s)) :=
      integral_mono hmem.integrable_sq hgint hsq
    refine h1.trans ?_
    have hint' : ∫ z, g z ∂(oneParticleMeasure (F N s)) = K * ∫ z, F N s z ^ (-(1 / 4 : ℝ))
        ∂(oneParticleMeasure (F N s)) := integral_const_mul _ _
    rw [hint']
    have hI : ∫ z, F N s z ^ (-(1 / 4 : ℝ)) ∂(oneParticleMeasure (F N s)) ≤ c.toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
        Real.rpow_nonneg (hpos z).le _) (hFm.pow_const _).aestronglyMeasurable]
      exact ENNReal.toReal_mono hc.ne hwμ
    exact mul_le_mul_of_nonneg_left hI hK0
  -- the observable as a function on configurations
  have hX : zspSelf α (F N) s = fun z => (N : ℝ)⁻¹ * ∑ i : Fin N, a (z i) := rfl
  have hXm : Measurable (zspSelf (N := N) α (F N) s) := by
    rw [hX]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ham.comp (measurable_pi_apply i))
  refine ⟨hXm, ?_⟩
  rw [hPL]
  have hmemN : ∀ i : Fin N, MemLp (fun Z : Config N => a (Z i)) 2
      (Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) :=
    fun i => hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => oneParticleMeasure (F N s)) i)
  have hL2 : MemLp (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) 2
      (Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) :=
    (memLp_finsetSum Finset.univ fun i _ => hmemN i).const_mul _
  have hiid := zsp7_iid (μ := oneParticleMeasure (F N s)) (N := N) hN1 ham hmem hmean
  have hsq_bound : ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) ^ 2
      ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) ≤ ε ^ 2 := by
    rw [hiid]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hM' : M ≤ ε ^ 2 * N := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1 hNM
      linarith [this, mul_comm (ε ^ 2) (N : ℝ)]
    have hinv : (N : ℝ)⁻¹ * M ≤ ε ^ 2 := by
      rw [inv_mul_le_iff₀ hNpos]
      linarith
    calc (N : ℝ)⁻¹ * ∫ z, a z ^ 2 ∂(oneParticleMeasure (F N s))
        ≤ (N : ℝ)⁻¹ * M := mul_le_mul_of_nonneg_left hsecond (by positivity)
      _ ≤ ε ^ 2 := hinv
  have hnn : 0 ≤ ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) ^ 2
      ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) :=
    integral_nonneg fun _ => sq_nonneg _
  refine (lintegral_abs_le_sqrt_sq hXm.aemeasurable).trans ?_
  have hsqL : ∫⁻ Z : Config N, ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) ^ 2)
      ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) =
      ENNReal.ofReal (∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s))) :=
    (ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  simp only [hX]
  rw [hsqL, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hsq_bound).trans_eq (Real.sqrt_sq he.le))

end RieszChaos.ProofsB

