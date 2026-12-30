module

public import RieszChaos.ProofsB.VarSup.ECTruncated
public import RieszChaos.ProofsB.VarSup.ECDiscarded
public import RieszChaos.ProofsB.VarSup.ECQuadSup
public import RieszChaos.ProofsB.VarSup.ECLevel
public import RieszChaos.ProofsB.EcSCont

/-! # Joint measurability of the stopped error on its integration window -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- A measurable version of the five-term global envelope. The agreement
is pointwise on the entire integration interval. -/
theorem varSup_ec_envelope (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in atTop, ∃ G : ℝ × Config N → ENNReal, Measurable G ∧
      ∀ p : ℝ × Config N, p.1 ∈ Ioc 0 T → G p = ecGlobalEnvelope (EcS.ecsModSetup D) T N p.1 p.2 := by
  let E := EcS.ecsModSetup D
  filter_upwards [EcS.ecs_hCont E hTpos hT, eventually_ge_atTop 1] with N hc hN
  let A (p : ℝ × Config N) (t : ℝ) := exactCoulombBackwardErrorTruncated E T N p.1 t p.2
  let B (p : ℝ × Config N) (t : ℝ) := exactCoulombBackwardErrorDisc E T N p.1 t p.2
  obtain ⟨U,hU,hu⟩ := varSup_window_sup hTpos Prod.fst measurable_fst A
    (fun p hp => hc p.1 ⟨hp.1.le,hp.2⟩ p.2) (by
      intro t ht
      refine ⟨_, (varSup_ec_truncated E hTpos hT hN ht).measurable, ?_⟩
      intro p hp
      simp only [A, ecwCl_eq ⟨hp.1.le,hp.2⟩])
  obtain ⟨V,hV,hv⟩ := varSup_window_sup hTpos Prod.fst measurable_fst B
    (fun p hp => ecv_discErr_cont D D.base.hT0 hN hTpos hT ⟨hp.1.le,hp.2⟩ p.2) (by
      intro t ht
      refine ⟨_, varSup_ec_discarded D hTpos hT hN ht, ?_⟩
      intro p hp
      simp only [B, E, ecwCl_eq ⟨hp.1.le,hp.2⟩])
  obtain ⟨Q,hQ,hq⟩ := varSup_ec_quad_sup E hTpos hT hN
  let W := fun p : ℝ × Config N =>
    ENNReal.ofReal |exactCoulombOneParticleTerm E N (ecwCl T p.1) p.2|
  have hW : Measurable W := (varSup_ec_one E hTpos hT N hN).abs.ennreal_ofReal
  refine ⟨fun p => W p + U p + V p + Q p, ((hW.add hU).add hV).add hQ, ?_⟩
  intro p hp
  dsimp only
  rw [hu p hp, hv p hp, hq p hp, ← add_assoc]
  simp only [W, ecwCl_eq ⟨hp.1.le,hp.2⟩]
  rfl

/-- Joint measurability of the likelihood-truncated integrand in Tonelli's
theorem, with zero values off the interval. -/
theorem varSup_ec_joint (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (γ : ℝ) :
    ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Ioc (0 : ℝ) T then
        (if exactCoulombLambda ((EcS.ecsModSetup D).S N) f p.2 p.1 ≤ γ * Real.log (N : ℝ)
          then ecGlobalEnvelope (EcS.ecsModSetup D) T N p.2 ((EcS.ecsModSetup D).S N p.2 p.1)
          else 0) else 0) := by
  filter_upwards [varSup_ec_envelope D hTpos hT] with N hN
  obtain ⟨G,hG,he⟩ := hN
  let E := EcS.ecsModSetup D
  have hflow : Measurable (fun p : Config N × ℝ => E.S N p.2 p.1) :=
    (EcS.ecs_measurable_uncurry_flowMod (D.flow N)).comp measurable_swap
  let K (p : Config N × ℝ) :=
    if p.2 ∈ Ioc (0 : ℝ) T then
      (if exactCoulombLambda (E.S N) f (ecwCl T p.2) p.1 ≤ γ * Real.log (N : ℝ)
        then G (p.2,E.S N p.2 p.1) else 0) else 0
  have hK : Measurable K :=
    Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
      (Measurable.ite (measurableSet_le (varSup_ec_level D hTpos hT N) measurable_const)
        (hG.comp (measurable_snd.prodMk hflow)) measurable_const) measurable_const
  convert hK using 1
  funext p
  by_cases hp : p.2 ∈ Ioc (0 : ℝ) T
  · simp only [K, if_pos hp, ecwCl_eq ⟨hp.1.le,hp.2⟩, he (p.2,E.S N p.2 p.1) hp]
    rfl
  · simp only [K, if_neg hp]

end RieszChaos.ProofsB
