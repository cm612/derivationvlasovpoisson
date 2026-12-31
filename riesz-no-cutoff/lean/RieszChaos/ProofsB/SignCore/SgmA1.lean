module

public import RieszChaos.ProofsB.SignCore.SgmA2

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ENNReal

variable {D : CutTrial} {r N₀ : ℕ}

theorem sgma_sgmZ_eq (p : SgmPar D r N₀) (Z : Config p.N) (x : SgmX r) :
    sgmZ { p with Z := Z } x = Function.extend (sgaRight ∘ p.blocks)
      (fun e => unscalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmaLc r x e)) Z := by
  simp only [sgmZ, sgaConfig, sgmPt, sgmaLc_apply]

theorem sgma_sgmL_eq (p : SgmPar D r N₀) (Z : Config p.N) (x : SgmX r) :
    sgmL { p with Z := Z } x = ∑ e, (Real.log (D.F p.N p.s (unscalePhase (signBPrime D.row p.N)
        (signH D.row p.N) (sgmaLc r x e))) + Real.log ((signBPrime D.row p.N ^ 2
        / signH D.row p.N) ^ 3)) := by
  simp only [sgmL, sgmPt, sgmaLc_apply]

theorem sgma_map_block {r : ℕ} (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    Measure.map (fun x : SgmX r => fun e => unscalePhase b h (sgmaLc r x e))
        (volume : Measure (SgmX r))
      = ENNReal.ofReal (((b ^ 2 / h) ^ 3)⁻¹) ^ r • (volume : Measure (Fin r → Phase)) := by
  have hPi : Measurable (fun w : Fin r → Phase => fun e => unscalePhase b h (w e)) :=
    measurable_pi_iff.mpr fun e => (sgma_unscale_meas b h).comp (measurable_pi_apply e)
  have hLc : Measurable (sgmaLc r) :=
    (LinearMap.continuous_of_finiteDimensional (sgmaLc r).toLinearMap).measurable
  rw [show (fun x : SgmX r => fun e => unscalePhase b h (sgmaLc r x e))
      = (fun w : Fin r → Phase => fun e => unscalePhase b h (w e)) ∘ sgmaLc r from rfl,
    ← Measure.map_map hPi hLc, sgma_map_lc, sgma_map_unscale_pi r b h hb hh]

/-- The real block identity for a measurable integrand. -/
theorem sgma_inner_real {r N : ℕ} (κ : Fin r → Fin N) (Fn : Phase → ℝ) (hF : ∀ z, 0 < Fn z)
    (hmeas : Measurable Fn) {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (Z : Config N)
    {X : Config N → ℝ} (hX : Measurable X) :
    ∫ x, X (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z)
        * Real.exp (∑ e, (Real.log (Fn (unscalePhase b h (sgmaLc r x e)))
          + Real.log ((b ^ 2 / h) ^ 3)))
      = ∫ w, X (Function.extend κ w Z) ∂(Measure.pi fun _ : Fin r => oneParticleMeasure Fn) := by
  classical
  have hJ : 0 < (b ^ 2 / h) ^ 3 := by positivity
  have hPi : Measurable (fun w : Fin r → Phase => fun e => unscalePhase b h (w e)) :=
    measurable_pi_iff.mpr fun e => (sgma_unscale_meas b h).comp (measurable_pi_apply e)
  have hLc : Measurable (sgmaLc r) :=
    (LinearMap.continuous_of_finiteDimensional (sgmaLc r).toLinearMap).measurable
  have hPiLc : Measurable (fun x : SgmX r => fun e => unscalePhase b h (sgmaLc r x e)) :=
    hPi.comp hLc
  have hXe : Measurable (fun w : Fin r → Phase => X (Function.extend κ w Z)) :=
    hX.comp ((sgma_extend_meas (α := Phase) κ).comp (measurable_const.prodMk measurable_id))
  have hφ : Measurable (fun z => ENNReal.ofReal (Fn z)) := hmeas.ennreal_ofReal
  have hρ : Measurable (fun w : Fin r → Phase => ∏ e, ENNReal.ofReal (Fn (w e))) :=
    Finset.measurable_prod _ fun e _ => hφ.comp (measurable_pi_apply e)
  haveI : SigmaFinite (volume.withDensity (fun z => ENNReal.ofReal (Fn z))) :=
    inferInstanceAs (SigmaFinite (oneParticleMeasure Fn))
  have hpi : Measure.pi (fun _ : Fin r => oneParticleMeasure Fn)
      = (Measure.pi fun _ : Fin r => (volume : Measure Phase)).withDensity
          (fun w : Fin r → Phase => ∏ e, ENNReal.ofReal (Fn (w e))) :=
    sdsa_pi_withDensity volume (fun z => ENNReal.ofReal (Fn z)) hφ r
  have hexp : ∀ x : SgmX r, Real.exp (∑ e, (Real.log (Fn (unscalePhase b h (sgmaLc r x e)))
          + Real.log ((b ^ 2 / h) ^ 3)))
        = (∏ e, Fn (unscalePhase b h (sgmaLc r x e))) * ((b ^ 2 / h) ^ 3) ^ r := by
    intro x
    have hterm : ∀ e : Fin r, Real.exp (Real.log (Fn (unscalePhase b h (sgmaLc r x e)))
        + Real.log ((b ^ 2 / h) ^ 3)) = Fn (unscalePhase b h (sgmaLc r x e)) * (b ^ 2 / h) ^ 3 :=
      fun e => by rw [Real.exp_add, Real.exp_log (hF _), Real.exp_log hJ]
    rw [Real.exp_sum]
    simp only [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hGm : Measurable (fun w : Fin r → Phase => X (Function.extend κ w Z) * ∏ e, Fn (w e)) :=
    hXe.mul (Finset.measurable_prod _ fun e _ => hmeas.comp (measurable_pi_apply e))
  have hint : ∀ x : SgmX r, X (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z)
        * Real.exp (∑ e, (Real.log (Fn (unscalePhase b h (sgmaLc r x e)))
          + Real.log ((b ^ 2 / h) ^ 3)))
      = (X (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z)
          * ∏ e, Fn (unscalePhase b h (sgmaLc r x e))) * ((b ^ 2 / h) ^ 3) ^ r := by
    intro x
    rw [hexp x]
    ring
  have hmapI : ∫ w, X (Function.extend κ w Z) * ∏ e, Fn (w e)
      ∂(Measure.map (fun x : SgmX r => fun e => unscalePhase b h (sgmaLc r x e))
          (volume : Measure (SgmX r)))
      = ∫ x, X (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z)
          * ∏ e, Fn (unscalePhase b h (sgmaLc r x e)) ∂(volume : Measure (SgmX r)) :=
    integral_map hPiLc.aemeasurable hGm.aestronglyMeasurable
  have hρtoReal : ∀ w : Fin r → Phase,
      (∏ e, ENNReal.ofReal (Fn (w e))).toReal = ∏ e, Fn (w e) := fun w => by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun e _ => ENNReal.toReal_ofReal (hF _).le
  have hGeq : ∫ w, X (Function.extend κ w Z) * ∏ e, Fn (w e)
      ∂(volume : Measure (Fin r → Phase))
      = ∫ w, (∏ e, ENNReal.ofReal (Fn (w e))).toReal • X (Function.extend κ w Z)
          ∂(volume : Measure (Fin r → Phase)) :=
    integral_congr_ae (ae_of_all _ fun w => by dsimp only; rw [hρtoReal w, smul_eq_mul, mul_comm])
  rw [integral_congr_ae (ae_of_all _ hint), integral_mul_const, ← hmapI, sgma_map_block b h hb hh,
    integral_smul_measure, smul_eq_mul, hpi,
    integral_withDensity_eq_integral_toReal_smul hρ
      (ae_of_all _ fun w => ENNReal.prod_lt_top fun e _ => ENNReal.ofReal_lt_top),
    hGeq, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hJ.le), mul_right_comm,
    ← mul_pow, inv_mul_cancel₀ hJ.ne', one_pow, one_mul]
  rfl

/-- The a.e. transfer of an identity from the replaced marks to the block variables. -/
theorem sgma_ae_block {r N : ℕ} (κ : Fin r → Fin N) (Fn : Phase → ℝ) (hF : ∀ z, 0 < Fn z)
    (hmeas : Measurable Fn) {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (Z : Config N)
    {F1 F2 : Config N → ℝ}
    (hXY : ∀ᵐ w ∂(Measure.pi fun _ : Fin r => oneParticleMeasure Fn),
      F1 (Function.extend κ w Z) = F2 (Function.extend κ w Z)) :
    ∀ᵐ x ∂(volume : Measure (SgmX r)),
      F1 (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z)
        = F2 (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z) := by
  classical
  have hPi : Measurable (fun w : Fin r → Phase => fun e => unscalePhase b h (w e)) :=
    measurable_pi_iff.mpr fun e => (sgma_unscale_meas b h).comp (measurable_pi_apply e)
  have hLc : Measurable (sgmaLc r) :=
    (LinearMap.continuous_of_finiteDimensional (sgmaLc r).toLinearMap).measurable
  have hPiLc : Measurable (fun x : SgmX r => fun e => unscalePhase b h (sgmaLc r x e)) :=
    hPi.comp hLc
  have hφ : Measurable (fun z => ENNReal.ofReal (Fn z)) := hmeas.ennreal_ofReal
  have hρ : Measurable (fun w : Fin r → Phase => ∏ e, ENNReal.ofReal (Fn (w e))) :=
    Finset.measurable_prod _ fun e _ => hφ.comp (measurable_pi_apply e)
  haveI : SigmaFinite (volume.withDensity (fun z => ENNReal.ofReal (Fn z))) :=
    inferInstanceAs (SigmaFinite (oneParticleMeasure Fn))
  have hpi : Measure.pi (fun _ : Fin r => oneParticleMeasure Fn)
      = (Measure.pi fun _ : Fin r => (volume : Measure Phase)).withDensity
          (fun w : Fin r → Phase => ∏ e, ENNReal.ofReal (Fn (w e))) :=
    sdsa_pi_withDensity volume (fun z => ENNReal.ofReal (Fn z)) hφ r
  have hW : ∀ᵐ w ∂(volume : Measure (Fin r → Phase)), F1 (Function.extend κ w Z) = F2 (Function.extend κ w Z) := by
    rw [hpi] at hXY
    filter_upwards [(ae_withDensity_iff hρ).mp hXY] with w hw
    exact hw (Finset.prod_ne_zero_iff.mpr fun e _ => (ENNReal.ofReal_pos.mpr (hF _)).ne')
  have h1 : ∀ᵐ y ∂(Measure.map (fun x : SgmX r => fun e => unscalePhase b h (sgmaLc r x e))
      (volume : Measure (SgmX r))), F1 (Function.extend κ y Z) = F2 (Function.extend κ y Z) := by
    rw [sgma_map_block b h hb hh]
    exact Measure.ae_smul_measure hW _
  exact ae_of_ae_map hPiLc.aemeasurable h1

/-- The Tonelli-type identity for measurable integrable integrands. -/
theorem sgm_fubini_meas (hpos : ∀ N s z, 1 ≤ N → s ∈ Icc 0 D.T → 0 < D.F N s z)
    {r N₀ : ℕ} (p : SgmPar D r N₀) {X : Config p.N → ℝ} (hXm : Measurable X)
    (hX : Integrable X (productLaw (D.F p.N) p.s p.N)) :
    ∫ Z, X Z ∂productLaw (D.F p.N) p.s p.N =
      ∫ Z, (∫ x, X (sgmZ { p with Z := Z } x) * Real.exp (sgmL { p with Z := Z } x))
        ∂productLaw (D.F p.N) p.s p.N := by
  have hN : 1 ≤ p.N := p.hN.2
  have hs' : p.s ∈ profileTimeInterval D.T := by
    unfold profileTimeInterval
    exact ⟨p.hs.1, by linarith [p.hs.2]⟩
  have hF : ∀ z, 0 < D.F p.N p.s z := fun z => hpos p.N p.s z hN p.hs
  have hmeas : Measurable (D.F p.N p.s) := D.meas p.N hN p.s hs'
  haveI : IsProbabilityMeasure (oneParticleMeasure (D.F p.N p.s)) := D.prob p.N hN p.s hs'
  have hμ : productLaw (D.F p.N) p.s p.N
      = Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s) := rfl
  have hb : 0 < signBPrime D.row p.N := signBPrime_pos' D.row hN
  have hh : 0 < signH D.row p.N := signH_pos'' D.row hN
  have hinner : ∀ Z : Config p.N,
      (∫ x, X (sgmZ { p with Z := Z } x) * Real.exp (sgmL { p with Z := Z } x))
        = ∫ w, X (Function.extend (sgaRight ∘ p.blocks) w Z)
            ∂(Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s)) := by
    intro Z
    simp only [sgma_sgmZ_eq, sgma_sgmL_eq]
    exact sgma_inner_real (sgaRight ∘ p.blocks) (D.F p.N p.s) hF hmeas hb hh Z hXm
  have hκ : Function.Injective (sgaRight ∘ p.blocks) := sgaRight_injective p.disj
  have hΘ := sgma_extend_meas (α := Phase) (sgaRight ∘ p.blocks)
  have hmap := sgma_extend_map (sgaRight ∘ p.blocks) hκ (oneParticleMeasure (D.F p.N p.s))
  rw [hμ] at hX ⊢
  have hXI : Integrable X (Measure.map (fun q : (Fin p.N → Phase) × (Fin r → Phase) =>
      Function.extend (sgaRight ∘ p.blocks) q.2 q.1)
      ((Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s)).prod
        (Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s)))) := by
    rw [hmap]
    exact hX
  have hΘint : Integrable (fun q : (Fin p.N → Phase) × (Fin r → Phase) =>
      X (Function.extend (sgaRight ∘ p.blocks) q.2 q.1))
      ((Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s)).prod
        (Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s))) :=
    (integrable_map_measure hXm.aestronglyMeasurable hΘ.aemeasurable).mp hXI
  have key : ∫ Z, X Z ∂(Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s))
      = ∫ q, X (Function.extend (sgaRight ∘ p.blocks) q.2 q.1)
          ∂((Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s)).prod
            (Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s))) := by
    conv_lhs => rw [← hmap]
    exact integral_map hΘ.aemeasurable hXm.aestronglyMeasurable
  simp only [hinner]
  exact key.trans (integral_prod _ hΘint)

/-- A1. The Fubini identity for integrable integrands on the sign-block configuration. -/
theorem sgm_fubini (hpos : ∀ N s z, 1 ≤ N → s ∈ Icc 0 D.T → 0 < D.F N s z)
    {r N₀ : ℕ} (p : SgmPar D r N₀) {X : Config p.N → ℝ}
    (hX : Integrable X (productLaw (D.F p.N) p.s p.N)) :
    ∫ Z, X Z ∂productLaw (D.F p.N) p.s p.N =
      ∫ Z, (∫ x, X (sgmZ { p with Z := Z } x) * Real.exp (sgmL { p with Z := Z } x))
        ∂productLaw (D.F p.N) p.s p.N := by
  have hN : 1 ≤ p.N := p.hN.2
  have hs' : p.s ∈ profileTimeInterval D.T := by
    unfold profileTimeInterval
    exact ⟨p.hs.1, by linarith [p.hs.2]⟩
  have hF : ∀ z, 0 < D.F p.N p.s z := fun z => hpos p.N p.s z hN p.hs
  have hmeas : Measurable (D.F p.N p.s) := D.meas p.N hN p.s hs'
  haveI : IsProbabilityMeasure (oneParticleMeasure (D.F p.N p.s)) := D.prob p.N hN p.s hs'
  have hb : 0 < signBPrime D.row p.N := signBPrime_pos' D.row hN
  have hh : 0 < signH D.row p.N := signH_pos'' D.row hN
  have hae : X =ᵐ[productLaw (D.F p.N) p.s p.N] hX.1.mk X := hX.1.ae_eq_mk
  have hYi : Integrable (hX.1.mk X) (productLaw (D.F p.N) p.s p.N) := hX.congr hae
  have hYm : Measurable (hX.1.mk X) := hX.1.stronglyMeasurable_mk.measurable
  have hκ : Function.Injective (sgaRight ∘ p.blocks) := sgaRight_injective p.disj
  have hmap := sgma_extend_map (sgaRight ∘ p.blocks) hκ (oneParticleMeasure (D.F p.N p.s))
  have hΘ := sgma_extend_meas (α := Phase) (sgaRight ∘ p.blocks)
  have hae' : ∀ᵐ y ∂(Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s)),
      X y = hX.1.mk X y := by
    rw [← show productLaw (D.F p.N) p.s p.N
      = Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s) from rfl]
    exact hae
  have hq : ∀ᵐ q ∂((Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s)).prod
      (Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s))),
      X (Function.extend (sgaRight ∘ p.blocks) q.2 q.1)
        = hX.1.mk X (Function.extend (sgaRight ∘ p.blocks) q.2 q.1) :=
    ae_of_ae_map hΘ.aemeasurable (p := fun y => X y = hX.1.mk X y) (by rw [hmap]; exact hae')
  have hZ : ∀ᵐ Z ∂(Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s)),
      ∀ᵐ w ∂(Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s)),
        X (Function.extend (sgaRight ∘ p.blocks) w Z)
          = hX.1.mk X (Function.extend (sgaRight ∘ p.blocks) w Z) :=
    Measure.ae_ae_of_ae_prod hq
  rw [integral_congr_ae hae, sgm_fubini_meas hpos p hYm hYi]
  apply integral_congr_ae
  filter_upwards [hZ] with Z hZZ
  simp only [sgma_sgmZ_eq, sgma_sgmL_eq]
  apply integral_congr_ae
  filter_upwards [sgma_ae_block (sgaRight ∘ p.blocks) (D.F p.N p.s) hF hmeas hb hh Z hZZ]
    with x hx
  rw [hx]

end RieszChaos.ProofsB
