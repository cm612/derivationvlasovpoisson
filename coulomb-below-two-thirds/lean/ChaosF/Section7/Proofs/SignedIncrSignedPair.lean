module

public import ChaosF.Section7.Proofs.SignedIncrConditionalFiber
public import ChaosF.Section7.Proofs.SignedIncrAbsoluteAssembly
public import ChaosF.Section7.Proofs.SignedIncrSignedTime
public import ChaosF.Section7.Proofs.SignedIncrCoarseWindow

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped NNReal ENNReal

/-- Disintegrate the signed increment with the same absolute
integrability and the same coarse encounter window. Only the
one-coordinate signed estimate is supplied by the caller. -/
theorem signed_incr_signed_pair (Bs : ℕ → ℝ) :
    ∃ C C₀ C₁ : ℝ, 0<C ∧ 0<C₀ ∧ 0<C₁ ∧
      ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N)
      (P : Prof) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ) (hρ : F.E.ε N ≤ scRho N)
      (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (A : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (hne : (M e).1 ≠ (M e).2)
      (B V : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V)
      (K : ℝ≥0) (hK : LipschitzWith K F.P.ω)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hb₁ : scBf N ≤ 1) (hs : 8*scRf N ≤ scBf N) (hv : 2*Cf*scTau N ≤ scBf N/4)
      (hrho : scRho N ≤ scRf N/2) (hV' : V ≤ scRf N/2),
      let s := L.I.a
      let i := (M e).1
      let j := (M e).2
      let R := scRf N
      let J := Icc L.I.b L.T'
      let p := F.offDens N s (Zh i)
      let μ := F.offLaw N s (Zh i)
      let ν := F.offLaw N s (Zh j)
      Measurable p → (∀ x, 0 ≤ p x ∧ p x ≤ B) → (∀ x, 1<‖x‖ → p x=0) →
      μ {x | 1<‖x‖} = 0 → IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖ →
      (∀ y t, t ∈ J →
        let Z (x : Pos) := shift Zh (freeze M A e (glue M ξ (Function.update ω e (x,y))))
        let Z₀ (x : Pos) := frozenRawArray Zh M ξ A ω e x
        let Y₀ (x : Pos) := (F.path s (Z₀ x) i t+F.corr s (Z₀ x) i j t).1
        let Q (x : Pos) := Qhat F L χ Zh (signedIncrRawLeft Zh M ξ A ω e x y) i j t
        (∀ x, ‖x‖ ≤ 1 → F.mult s (Z x) i j=0) ∨
        ((∀ x, ‖x‖ ≤ 1 → F.mult s (Z x) i j ≠ 0 → F.den s (Z x) i j=1) ∧
         (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ (frozenNormalize R Y₀) x) ∧
         (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y₀) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
         (∀ x ∈ ball (0:Pos) 3, ‖Q x‖ ≤ V ∧ DifferentiableAt ℝ Q x ∧ ‖fderiv ℝ Q x‖ ≤ R/8) ∧
         ‖Q 0‖ ≤ R/8)) →
      ∀ K δ : ℝ, 0 ≤ K → 0 ≤ δ →
      (∀ y t, t ∈ J → ‖(F.rel s Zh i j t).1‖ ≤ 8*R →
        let Z (x : Pos) := shift Zh (freeze M A e (glue M ξ (Function.update ω e (x,y))))
        let Y (x : Pos) := ypos F L false (Z x) i j t
        let Q (x : Pos) := Qhat F L χ Zh (Z x) i j t
        let D := fineK F.E F.Kt N
        |∫ x,(charge N*(F.mult s (Z x) i j*F.mark s (Z x) L.Em i j)) *
          inner ℝ (D (Y x+Q x)-D (Y x)) (F.coef s (Z x) i j t) ∂μ| ≤ 
          K*(charge N/R^3*V)*(min 1 ‖(F.rel s Zh i j F.α).2‖)*δ) →
      |∫ xy, Xinc F L χ Zh M ξ A (Function.update ω e xy) e ∂(F.pairLaw s Zh M e)| ≤ 
        (64*K)*(charge N/R^2*V)*δ := by
  obtain ⟨C,C₀,C₁,hC,hC₀,hC₁,hf⟩ := signed_incr_conditional_absolute_fiber Bs
  refine ⟨C,C₀,C₁,hC,hC₀,hC₁,?_⟩
  intro F N n L χ Zh P T pad Cf cf h hP Λ hL hρ M hM ξ A ω e hne B V hB hV K hK
    hexp hb₁ hs hv hrho hV'
  dsimp only
  intro hp hpb hps hUnit hμ hν hw hgeom Z δ hZ hδ hSigned
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let R := scRf N
  let J := Icc L.I.b L.T'
  let τ := (volume : Measure ℝ).restrict J
  let p := F.offDens N s (Zh i)
  let μ := F.offLaw N s (Zh i)
  let ν := F.offLaw N s (Zh j)
  let w₀ := ‖(F.rel s Zh i j F.α).2‖
  let w := min 1 w₀
  let S := {t ∈ J | ‖(F.rel s Zh i j t).1‖ ≤ 8*R}
  let ℓ := C₀+C₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)
  let Lg := 3*Cf*C*B*ℓ
  let E := Lg*(charge N/R^3*V)*w
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hR : 0<R := Real.rpow_pos_of_pos hN _
  have hb : 0<scBf N := Real.rpow_pos_of_pos hN _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hN _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hc : 0 ≤ Cf := h.env.data.C_pos.le
  have hw₀ : 0<w₀ := (half_pos hb).trans_le hw
  have hsl : 2*Cf*scTau N ≤ w₀/2 := hv.trans (by linarith)
  have hr : 0 ≤ 8*R := by positivity
  obtain ⟨hw',hSm,hSv⟩ := signed_incr_coarse_window s Zh P Bs T pad Cf cf h i j L.I.b L.T'
    (8*R) hL.order hL.stop hr hw₀ hsl
  have hvol : τ S ≤ ENNReal.ofReal (64*R/w) := by
    convert hSv using 2 <;> ring
  have hℓ : 0 ≤ ℓ := by
    have hz : 1 ≤ (2*scRho N)/(F.E.ε N) := (le_div_iff₀ hε).2 (by linarith)
    unfold ℓ
    have := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hz
    positivity
  have hLg : 0 ≤ Lg := by unfold Lg; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  letI : IsProbabilityMeasure ν := hν
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨G,hG,hGe,hX⟩ := signed_incr_conditional_kernel L χ Zh P Bs T pad Cf cf h hP hL hρ M ξ A ω e
  have hunit : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 := by
    simpa only [mem_setOf_eq,not_lt] using (measure_eq_zero_iff_ae_notMem.mp hUnit)
  have hFib : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν,
      Integrable (fun x => G ((x,y),t)) μ ∧
      (∫ x, |G ((x,y),t)| ∂μ) ≤ S.indicator (fun _ => E) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine ae_of_all _ fun y => ?_
    obtain hzero | ⟨hden,hYd,hYn,hQ,hQ₀⟩ := hgeom y t ht
    · have hz : (fun x => G ((x,y),t)) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [hunit] with x hx
        rw [hGe (x,y) t ht]
        rw [hzero x hx,zero_mul,mul_zero,zero_mul]
      refine ⟨(integrable_zero Pos ℝ μ).congr hz.symm,?_⟩
      have hzI : (∫ x, |G ((x,y),t)| ∂μ) = 0 := by
        simpa only [abs_zero,integral_zero] using
          (integral_congr_ae (hz.mono (fun x hx => congrArg abs hx)))
      rw [hzI]
      exact indicator_nonneg (fun _ _ => hE) _
    · obtain ⟨hi,hbnd⟩ := hf L χ Zh P T pad Cf cf h hP hL hρ M hM ξ A ω e y hne t ht
        p hp B V hB hV hpb hps hUnit K hK hexp hb₁ hs (hv.trans (by linarith)) hrho hV'
        hw hden hYd hYn hQ hQ₀
      have hInt : Integrable (fun x => G ((x,y),t)) μ := hi.congr <|
        ae_of_all _ (fun x => (hGe (x,y) t ht).symm)
      refine ⟨hInt,?_⟩
      by_cases htS : t ∈ S
      · rw [indicator_of_mem htS]
        calc
          _ ≤ charge N*((3*Cf*w)*(V*(C*B*R^(-(3:ℝ))*ℓ))) := by
            simp_rw [hGe _ t ht]
            exact hbnd
          _ = E := by
            unfold E Lg
            have hp₃ : R^(3:ℝ)=R^3 := Real.rpow_natCast R 3
            rw [Real.rpow_neg hR.le,hp₃]
            simp only [div_eq_mul_inv,inv_pow]
            ring
      · have hfar : 8*R < ‖(F.rel s Zh i j t).1‖ := by
          by_contra! hn
          exact htS ⟨ht,hn⟩
        have hz : (fun x => G ((x,y),t)) =ᵐ[μ] fun _ => 0 := by
          filter_upwards [hunit] with x hx
          let η := freeze M A e (glue M ξ (Function.update ω e (x,y)))
          let Z := shift Zh η
          let D := fineK F.E F.Kt N
          let q := Qhat F L χ Zh Z i j t
          have hx₃ : x ∈ ball (0:Pos) 3 := mem_ball.mpr (by rw [dist_zero_right]; linarith)
          have hqa : ‖q‖ ≤ R := by
            have hh := ((hQ x hx₃).1.trans hV').trans (show R/2 ≤ R by linarith)
            simpa only [q,Z,η,signed_incr_raw_left_eq Zh M hM ξ A ω e x y hx] using hh
          have hta : t ∈ Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
          have hη := signed_incr_frozen_unit M ξ A (Function.update ω e (x,y)) e
          have hD : ∀ z, scRho N<‖z‖ → D z=0 :=
            fun _ hz => cap_fine_support h.env.cut h.ok.smoothed hε hρ hz.le
          have hr' : scRho N ≤ R := hrho.trans (show R/2 ≤ R by linarith)
          have hq₀ : ‖(0:Pos)‖ ≤ R := by simpa using hR.le
          have hz₁ := (signed_incr_visit_support s Zh η hη P Bs T pad Cf cf h hexp i j t hta
            D (scRho N) hr' hD q hqa hfar).1
          have hz₂ := (signed_incr_visit_support s Zh η hη P Bs T pad Cf cf h hexp i j t hta
            D (scRho N) hr' hD 0 hq₀ hfar).1
          have heq : ypos F L false Z i j t=(F.dz s Z i j t).1 := rfl
          rw [hGe (x,y) t ht]
          change _ * inner ℝ (D (ypos F L false Z i j t+q)-D (ypos F L false Z i j t))
            (F.coef s Z i j t) = 0
          rw [heq,hz₁,←add_zero ((F.dz s Z i j t).1),hz₂,sub_self,inner_zero_left,mul_zero]
        rw [indicator_of_notMem htS]
        exact le_of_eq (by simpa only [abs_zero,integral_zero] using
          (integral_congr_ae (hz.mono (fun x hx => congrArg abs hx))))
  have hsign : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν, |∫ x,G ((x,y),t) ∂μ| ≤ 
      S.indicator (fun _ => Z*1*(charge N/R^3*V)*w*δ) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hFib] with t ht hF
    filter_upwards [hF] with y hy
    by_cases htS : t ∈ S
    · rw [indicator_of_mem htS,mul_one]
      simp_rw [hGe _ t ht]
      exact hSigned y t ht htS.2
    · rw [indicator_of_notMem htS] at hy ⊢
      exact abs_integral_le_integral_abs.trans hy.2
  have hmom := signed_incr_signed_from_sections μ ν τ G hG S hSm
    Z 64 1 (charge N) R V w δ E hZ (by norm_num) zero_le_one hq hR hV hw' hδ hE
    hvol hFib hsign
  rw [show F.pairLaw s Zh M e=μ.prod ν from rfl]
  simp_rw [hX]
  exact hmom.trans_eq (by ring)

end ChaosF.S7
