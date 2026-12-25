module

public import RieszChaos.ProofsB.VarSup.Joint
public import RieszChaos.ProofsB.VarSup.Integrate
public import RieszChaos.ProofsB.VarSup.Uniform

/-! # Integrating kernels under uniform row and column bounds -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {t δ : ℝ} {R : ℝ≥0∞}

private theorem time_row (K : ℝ → Phase → Phase → ℝ)
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2))
    (ht : t ≤ δ) (h : ∀ s ∈ Icc 0 t, VarSupUniform μ (K s) R) (x : Phase) :
    (∫⁻ z, ∫⁻ s in Icc 0 t, ‖K s x z‖ₑ ∂volume ∂μ) ≤ ENNReal.ofReal δ * R := by
  have hm' : Measurable (fun p : Phase × ℝ => ‖K p.2 x p.1‖ₑ) :=
    hm.eNorm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Icc 0 t, R := setLIntegral_mono' measurableSet_Icc fun s hs => (h s hs).row x
    _ ≤ _ := by
      rw [lintegral_const, mul_comm]
      simpa [Real.volume_Icc] using mul_le_mul' (ENNReal.ofReal_le_ofReal ht) (le_refl R)

theorem varSup_time_rep (A : ℝ → VarSupOp μ) (K : ℝ → Phase → Phase → ℝ)
    (ha : Continuous A)
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2))
    (ht : t ∈ Icc 0 δ) (h : ∀ s ∈ Icc 0 t, VarSupUniform μ (K s) R)
    (hr : ∀ s ∈ Icc 0 t, RepresentsIntegralOperator (K s) (A s)) :
    VarSupUniform μ (fun x z => ∫ s in Icc 0 t, K s x z) (ENNReal.ofReal δ * R) ∧
    RepresentsIntegralOperator (fun x z => ∫ s in Icc 0 t, K s x z)
      (∫ s in (0:ℝ)..t, A s) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 t)
  let G (x z : Phase) := ∫⁻ s, ‖K s x z‖ₑ ∂ν
  let S := ENNReal.ofReal δ * R
  have hS : S < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h 0 ⟨le_rfl,ht.1⟩).fin
  have hg : Measurable (uncurry G) := hm.eNorm.lintegral_prod_left'
  have hrow (x) : (∫⁻ z, G x z ∂μ) ≤ S := time_row K hm ht.2 h x
  have hcol (z) : (∫⁻ x, G x z ∂μ) ≤ S :=
    time_row (fun s x y => K s y x)
      (hm.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)))
      ht.2 (fun s hs => (h s hs).flip) z
  have hu (L : Phase → Phase → ℝ) (hl : Measurable (uncurry L))
      (hb : ∀ x z, ‖L x z‖ₑ ≤ G x z) : VarSupUniform μ L S :=
    ⟨hl,hS,fun x => (lintegral_mono (hb x)).trans (hrow x),
      fun z => (lintegral_mono (fun x => hb x z)).trans (hcol z)⟩
  have hi := hu (fun x z => ∫ s, K s x z ∂ν)
    hm.stronglyMeasurable.integral_prod_left'.measurable
    (fun x z => eNorm_integral_le_lintegral_eNorm _)
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  refine varSup_integral_rep ν A K ha.continuousOn.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono hr) ?_ (.inl hi.schur)
  refine varSup_joint ν K hm G hg (fun _ _ => le_rfl) ?_
    (.inl (hu (fun x z => (G x z).toReal) hg.ennreal_toReal ?_).schur)
  · apply ae_lt_top hg
    apply ne_of_lt
    rw [lintegral_prod _ hg.aemeasurable]
    exact (lintegral_mono hrow).trans_lt (by simpa using hS)
  · intro x z
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le

end RieszChaos.ProofsB
