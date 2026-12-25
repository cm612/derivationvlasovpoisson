module

public import ChaosF.Section7.Proofs.SignedIncrRestoreSixRows
public import ChaosF.Section7.Proofs.SignedIncrRestoreSpatialTimeLaw

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

set_option maxHeartbeats 650000 in
theorem signed_restore_six_product (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (p : Fin n → Prop) [DecidablePred p]
      (hrow : ∀ e : {e // p e}, let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4)
      (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
      (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
      (μ ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
      (hμ : ∀ e : {e // p e}, μ e.1 = volume.withDensity (g e.1)) (B : ℝ≥0∞)
      (hB : ∀ i x, g i x ≤ B) (hu : ∀ i x, 1 < ‖x‖ → g i x = 0)
      (C₁ C₂ : {e // p e} → Finset (Fin n))
      (J : {e // p e} → Set ℝ) (hJ : ∀ e, MeasurableSet (J e))
      (hJt : ∀ e, J e ⊆ Icc L.I.b L.T')
      (H₁ H₂ H₃ : {e // p e} → Pos → ℝ)
      (hm₁ : ∀ e, Measurable (H₁ e)) (hm₂ : ∀ e, Measurable (H₂ e)) (hm₃ : ∀ e, Measurable (H₃ e))
      (C U W P₁ P₂ P₃ : {e // p e} → ℝ≥0∞)
      (h₁ : ∀ e, (∫⁻ x,ENNReal.ofReal (H₁ e x)) ≤ P₁ e)
      (h₂ : ∀ e, (∫⁻ x,ENNReal.ofReal (H₂ e x)) ≤ P₂ e)
      (h₃ : ∀ e, (∫⁻ x,ENNReal.ofReal (H₃ e x)) ≤ P₃ e),
      let Z (A : {e // p e} → Finset (Fin n)) (e : {e // p e}) (ω : Fin n → Pos × Pos) :=
        shift Zh (freeze M (A e) e (glue M ξ ω))
      let f (e : {e // p e}) (ω : Fin n → Pos × Pos) :=
        ENNReal.ofReal |Xinc F L χ Zh M ξ (C₁ e) ω e-Xinc F L χ Zh M ξ (C₂ e) ω e|
      (∀ ω e,
        let x t := (F.dz L.I.a (Z C₁ e ω) (M e).1 (M e).2 t).1
        let y t := (F.dz L.I.a (Z C₂ e ω) (M e).1 (M e).2 t).1
        let q := Qhat F L χ Zh (Z C₁ e ω) (M e).1 (M e).2
        let r := Qhat F L χ Zh (Z C₂ e ω) (M e).1 (M e).2
        f e ω ≤ ∫⁻ t in J e, C e *
          (U e*(ENNReal.ofReal (H₁ e (x t+q t))+ENNReal.ofReal (H₁ e (x t)))+
            (ENNReal.ofReal (H₂ e (x t+q t))+ENNReal.ofReal (H₂ e (x t+r t)))+
            W e*(∫⁻ u in Icc (0:ℝ) 1,
              ENNReal.ofReal (H₃ e (x t+u • r t))+ENNReal.ofReal (H₃ e (y t+u • r t))))) →
      (∫⁻ ω, ∏ e : {e // p e}, f e ω ∂(Measure.pi fun i => (μ i).prod (ν i))) ≤
        ∏ e : {e // p e}, B*(ENNReal.ofReal (4/scRf N))^3*C e*
          (2*(U e*P₁ e+P₂ e+W e*P₃ e))*volume (J e) := by
  obtain ⟨K,hK,hspatial⟩ := signed_restore_spatial_time_for_law Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom Zh M hM ξ p _
    hrow g hg hp μ ν _ _ hμ B hB hu C₁ C₂ J hJ hJt H₁ H₂ H₃ hm₁ hm₂ hm₃ C U W P₁ P₂ P₃ h₁ h₂ h₃
  dsimp only
  intro hf
  let G (e : {e // p e}) := restoreSixTests (C e) (U e) (W e) (H₁ e) (H₂ e) (H₃ e)
  let A (e : {e // p e}) := restoreSixBase (C₁ e) (C₂ e)
  let Q (e : {e // p e}) := restoreSixShift (C₁ e) (C₂ e)
  have hG e k : Measurable (G e k) := restore_six_measurable _ _ _ _ _ _ (hm₁ e) (hm₂ e) (hm₃ e) k
  have hres := hspatial L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ p hrow g hg hp μ ν hμ B hB hu A A Q (fun _ _ _ => 0) (fun _ k u => restoreSixFraction u k)
    (fun _ _ => measurable_const) (fun _ k => restore_six_fraction_measurable k)
    (fun _ _ _ _ => ⟨le_rfl,zero_le_one⟩) (fun _ k u hu => restore_six_fraction_bound k u hu)
    J hJ hJt G hG
    (fun e ω => ENNReal.ofReal |Xinc F L χ Zh M ξ (C₁ e) ω e-Xinc F L χ Zh M ξ (C₂ e) ω e|)
  refine (hres ?_).trans ?_
  · intro ω e
    refine (hf ω e).trans ?_
    apply lintegral_mono
    intro t
    let x := (F.dz L.I.a (shift Zh (freeze M (C₁ e) e (glue M ξ ω))) (M e).1 (M e).2 t).1
    let y := (F.dz L.I.a (shift Zh (freeze M (C₂ e) e (glue M ξ ω))) (M e).1 (M e).2 t).1
    let q := Qhat F L χ Zh (shift Zh (freeze M (C₁ e) e (glue M ξ ω))) (M e).1 (M e).2 t
    let r := Qhat F L χ Zh (shift Zh (freeze M (C₂ e) e (glue M ξ ω))) (M e).1 (M e).2 t
    have he (k : Fin 6) (u : ℝ) :
        (1-(0:ℝ)) • (F.dz L.I.a (shift Zh (freeze M (A e k) e (glue M ξ ω))) (M e).1 (M e).2 t).1 +
        (0:ℝ) • (F.dz L.I.a (shift Zh (freeze M (A e k) e (glue M ξ ω))) (M e).1 (M e).2 t).1 +
          restoreSixFraction u k • Qhat F L χ Zh (shift Zh (freeze M (Q e k) e (glue M ξ ω))) (M e).1 (M e).2 t =
          restoreSixArgs x y q r u k := by
      fin_cases k <;> simp [A,Q,x,y,q,r,restoreSixBase,restoreSixShift,restoreSixFraction,restoreSixArgs] <;> rfl
    dsimp only
    simp_rw [he]
    exact (restore_six_parameter (C e) (U e) (W e) (H₁ e) (H₂ e) (H₃ e) (hm₃ e) x y q r).symm.le
  · apply Finset.prod_le_prod
    intro e _
    exact mul_le_mul' (restore_six_mass (C e) (U e) (W e) (B*(ENNReal.ofReal (4/scRf N))^3)
      (H₁ e) (H₂ e) (H₃ e) (hm₁ e) (hm₂ e) (hm₃ e) (P₁ e) (P₂ e) (P₃ e) (h₁ e) (h₂ e) (h₃ e)) le_rfl

end ChaosF.S7
