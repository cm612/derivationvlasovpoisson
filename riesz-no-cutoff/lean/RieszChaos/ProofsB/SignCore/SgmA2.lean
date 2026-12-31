module

public import RieszChaos.ProofsB.SignCore.SgmDefs
public import RieszChaos.ProofsB.SignCore.SgmAVol
public import RieszChaos.ProofsB.SignCore.SgmAUnsc
public import RieszChaos.ProofsB.SignCore.SgmAPush
public import RieszChaos.ProofsB.SoftReverse.Sdsa0Pi

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ENNReal

variable {D : CutTrial} {r N₀ : ℕ}

/-- One block change of variables, with the Lebesgue weight of the exponential. -/
theorem sgma_inner_gen {r N : ℕ} (κ : Fin r → Fin N) (Fn : Phase → ℝ) (hF : ∀ z, 0 < Fn z)
    (hmeas : Measurable Fn) (hprob : IsProbabilityMeasure (oneParticleMeasure Fn))
    {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (Z : Config N) {X : Config N → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ x, X (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z)
        * ENNReal.ofReal (Real.exp (∑ e, (Real.log (Fn (unscalePhase b h (sgmaLc r x e)))
          + Real.log ((b ^ 2 / h) ^ 3))))
      = ∫⁻ w, X (Function.extend κ w Z) ∂(Measure.pi fun _ : Fin r => oneParticleMeasure Fn) := by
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
  haveI hSF : SigmaFinite (volume.withDensity (fun z => ENNReal.ofReal (Fn z))) :=
    inferInstanceAs (SigmaFinite (oneParticleMeasure Fn))
  have hpi : Measure.pi (fun _ : Fin r => oneParticleMeasure Fn)
      = (Measure.pi fun _ : Fin r => (volume : Measure Phase)).withDensity
          (fun w : Fin r → Phase => ∏ e, ENNReal.ofReal (Fn (w e))) :=
    sdsa_pi_withDensity volume (fun z => ENNReal.ofReal (Fn z)) hφ r
  have hcK : ENNReal.ofReal (((b ^ 2 / h) ^ 3)⁻¹) ^ r * ENNReal.ofReal ((b ^ 2 / h) ^ 3) ^ r = 1 := by
    rw [← mul_pow, ← ENNReal.ofReal_mul (inv_nonneg.mpr hJ.le), inv_mul_cancel₀ hJ.ne',
      ENNReal.ofReal_one, one_pow]
  have hexp : ∀ x : SgmX r, ENNReal.ofReal (Real.exp (∑ e, (Real.log (Fn (unscalePhase b h (sgmaLc r x e)))
          + Real.log ((b ^ 2 / h) ^ 3))))
        = (∏ e, ENNReal.ofReal (Fn (unscalePhase b h (sgmaLc r x e))))
          * ENNReal.ofReal ((b ^ 2 / h) ^ 3) ^ r := by
    intro x
    have hterm : ∀ e : Fin r, Real.exp (Real.log (Fn (unscalePhase b h (sgmaLc r x e)))
        + Real.log ((b ^ 2 / h) ^ 3)) = Fn (unscalePhase b h (sgmaLc r x e)) * (b ^ 2 / h) ^ 3 :=
      fun e => by rw [Real.exp_add, Real.exp_log (hF _), Real.exp_log hJ]
    rw [Real.exp_sum]
    simp only [hterm]
    rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => mul_nonneg (hF _).le hJ.le)]
    simp only [ENNReal.ofReal_mul' hJ.le, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hint : ∀ x : SgmX r, X (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z)
        * ENNReal.ofReal (Real.exp (∑ e, (Real.log (Fn (unscalePhase b h (sgmaLc r x e)))
          + Real.log ((b ^ 2 / h) ^ 3))))
      = (X (Function.extend κ (fun e => unscalePhase b h (sgmaLc r x e)) Z)
          * ∏ e, ENNReal.ofReal (Fn (unscalePhase b h (sgmaLc r x e))))
        * ENNReal.ofReal ((b ^ 2 / h) ^ 3) ^ r := by
    intro x
    rw [hexp x]
    ring
  have hG : Measurable (fun w : Fin r → Phase => X (Function.extend κ w Z) * ∏ e, ENNReal.ofReal (Fn (w e))) :=
    hXe.mul hρ
  have hmapE : Measure.map (fun x : SgmX r => fun e => unscalePhase b h (sgmaLc r x e))
      (volume : Measure (SgmX r))
      = ENNReal.ofReal (((b ^ 2 / h) ^ 3)⁻¹) ^ r • (volume : Measure (Fin r → Phase)) := by
    rw [show (fun x : SgmX r => fun e => unscalePhase b h (sgmaLc r x e))
        = (fun w : Fin r → Phase => fun e => unscalePhase b h (w e)) ∘ sgmaLc r from rfl,
      ← Measure.map_map hPi hLc, sgma_map_lc, sgma_map_unscale_pi r b h hb hh]
  have hGc : ∫⁻ w, (X (Function.extend κ w Z) * ∏ e, ENNReal.ofReal (Fn (w e)))
      ∂(volume : Measure (Fin r → Phase))
      = ∫⁻ w, ((∏ e, ENNReal.ofReal (Fn (w e))) * X (Function.extend κ w Z))
        ∂(volume : Measure (Fin r → Phase)) :=
    lintegral_congr fun w => mul_comm _ _
  rw [lintegral_congr hint, lintegral_mul_const' (ENNReal.ofReal ((b ^ 2 / h) ^ 3) ^ r) _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ← lintegral_map hG hPiLc, hmapE, lintegral_smul_measure, smul_eq_mul, hpi,
    lintegral_withDensity_eq_lintegral_mul _ hρ hXe, hGc, mul_right_comm, hcK, one_mul]
  rfl


/-- Tonelli identity for the replaced marks of a sign-block configuration. -/
theorem sgm_tonelli (hpos : ∀ N s z, 1 ≤ N → s ∈ Icc 0 D.T → 0 < D.F N s z)
    {r N₀ : ℕ} (p : SgmPar D r N₀) {X : Config p.N → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ Z, X Z ∂productLaw (D.F p.N) p.s p.N =
      ∫⁻ Z, (∫⁻ x, X (sgmZ { p with Z := Z } x)
        * ENNReal.ofReal (Real.exp (sgmL { p with Z := Z } x)))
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
      (∫⁻ x, X (sgmZ { p with Z := Z } x) * ENNReal.ofReal (Real.exp (sgmL { p with Z := Z } x)))
        = ∫⁻ w, X (Function.extend (sgaRight ∘ p.blocks) w Z)
            ∂(Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s)) := by
    intro Z
    have hz : ∀ x : SgmX r, sgmZ { p with Z := Z } x
        = Function.extend (sgaRight ∘ p.blocks)
            (fun e => unscalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmaLc r x e)) Z := by
      intro x
      simp only [sgmZ, sgaConfig, sgmPt, sgmaLc_apply]
    have hL : ∀ x : SgmX r, sgmL { p with Z := Z } x
        = ∑ e, (Real.log (D.F p.N p.s (unscalePhase (signBPrime D.row p.N) (signH D.row p.N)
            (sgmaLc r x e))) + Real.log ((signBPrime D.row p.N ^ 2 / signH D.row p.N) ^ 3)) := by
      intro x
      simp only [sgmL, sgmPt, sgmaLc_apply]
    simp only [hz, hL]
    exact sgma_inner_gen (sgaRight ∘ p.blocks) (D.F p.N p.s) hF hmeas inferInstance hb hh Z hX
  have hκ : Function.Injective (sgaRight ∘ p.blocks) := sgaRight_injective p.disj
  have hΘ := sgma_extend_meas (α := Phase) (sgaRight ∘ p.blocks)
  have hmap := sgma_extend_map (sgaRight ∘ p.blocks) hκ (oneParticleMeasure (D.F p.N p.s))
  have hf : AEMeasurable (fun q : (Fin p.N → Phase) × (Fin r → Phase) =>
      X (Function.extend (sgaRight ∘ p.blocks) q.2 q.1))
      ((Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s)).prod
        (Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s))) :=
    (hX.comp hΘ).aemeasurable
  have key : ∫⁻ Z, X Z ∂(Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s))
      = ∫⁻ q, X (Function.extend (sgaRight ∘ p.blocks) q.2 q.1)
          ∂((Measure.pi fun _ : Fin p.N => oneParticleMeasure (D.F p.N p.s)).prod
            (Measure.pi fun _ : Fin r => oneParticleMeasure (D.F p.N p.s))) := by
    conv_lhs => rw [← hmap]
    exact lintegral_map hX hΘ
  rw [hμ]
  simp only [hinner]
  exact Eq.trans key (lintegral_prod _ hf)

end RieszChaos.ProofsB
