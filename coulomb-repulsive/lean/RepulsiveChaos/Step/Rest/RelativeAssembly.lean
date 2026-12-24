module
public import RepulsiveChaos.Step.Rest.RelativeBootstrap
public import RepulsiveChaos.Step.Rest.PriceAlgebra

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- RP9: exact frozen relative comparison statement, including integrability
and the sum over all edges for each of the three physical kernels. -/
theorem relative_pair_comparison_assembly (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
    ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom →
    ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
      (∀ e ∈ internalEdges s S,
        relativeError s back e < 1/2 ∧
        relativeError s back e ≤ C*logScale N^K*(spacingD N)^3/edgeRadius s back e +
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e +
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
            spacingD N*edgeImpulse s back f/edgeRadius s back e)) ∧
      ∀ F ∈ ({coreForce (coreRadius δ N) σ,
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
          nearForce χ δ σ N} : Set (Pos → Pos)),
        (∀ e ∈ internalEdges s S, IntegrableOn (fun t =>
          charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
            F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖)
              (Icc s.a s.b) volume) ∧
        (∑ e ∈ internalEdges s S, ∫ t in Icc s.a s.b,
          charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
            F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤
            C*logScale N^K*spacingD N := by
  obtain ⟨C₁,hC₁,K₁,N₁,hboot⟩ := relative_bootstrap δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C₂,hC₂,N₂,hint⟩ := edge_force_difference_of_relative δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C₀,hC₀,N₃,hprice⟩ := edge_price_consequences δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  let C := C₁ + C₂*C₁*(2+C₀^2)*Cgeom
  have hC : 0 < C := by dsimp [C]; positivity
  let K := K₁+Kgeom+4
  refine ⟨C,hC,K,max (max N₁ (max N₂ N₃)) 2,?_⟩
  intro N hN s hs hδs hσs S hS back hP
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let D := spacingD N
  let L := logScale N
  let q := charge N
  let E := internalEdges s S
  let b := edgeImpulse s back
  let r := edgeRadius s back
  let u := edgeSpeed s back
  let adj := edgesInSameComponent s
  let Δ := relativeError s back
  let H (e : EdgeLabel N) := E.filter (fun f => f ≠ e ∧ adj e f)
  have hD : 0 < D := by unfold D spacingD; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN2
  have hLp : 0 < L := by linarith
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hqD : q=D^3 := by
    unfold q D charge spacingD
    rw [← Real.rpow_mul_natCast hNp.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one]
  have hC' : C₁ ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hb (e : EdgeLabel N) : 0 ≤ b e := edgeImpulse_nn s back e
  have hr (e : EdgeLabel N) (he : e ∈ E) : 0 < r e := by
    have h := step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne
    exact (show 0 < coreRadius s.δ N by unfold coreRadius; positivity).trans_le h.2.1
  have hu (e : EdgeLabel N) (he : e ∈ E) : 0 < u e :=
    (step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne).2.2.1
  have hu' (e : EdgeLabel N) (he : e ∈ E) : u e ≤ C₀*L :=
    (hprice N ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN)))
      s hs hδs S hS back hP e he).2.1
  have hboot' := hboot N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs S hS back hP
  have hsum (e : EdgeLabel N) (he : e ∈ E) :
      0 ≤ ∑ f ∈ H e,D*b f/r e := Finset.sum_nonneg fun f _ => div_nonneg (mul_nonneg hD.le (hb f)) (hr e he).le
  have hpow : L^K₁ ≤ L^K := pow_le_pow_right₀ hL (by dsimp [K]; omega)
  have hpow₁ : 1 ≤ L^K₁ := one_le_pow₀ hL
  constructor
  · intro e he
    refine ⟨(hboot' e he).1,?_⟩
    change Δ e ≤ C*L^K*D^3/r e+C*L*b e/u e+C*(∑ f ∈ H e,D*b f/r e)
    refine (hboot' e he).2.trans ?_
    have h1 : C₁*L^K₁*D^3/r e ≤ C*L^K*D^3/r e :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hC' hpow (by positivity) hC.le) (by positivity)) (hr e he).le
    have h2 : C₁*L*b e/u e ≤ C*L*b e/u e :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hLp.le) (hb e)) (hu e he).le
    have h3 := mul_le_mul_of_nonneg_right hC' (hsum e he)
    exact add_le_add (add_le_add h1 h2) h3
  intro F hF
  let g (e : EdgeLabel N) (t : ℝ) := q*‖F ((physical s t e.1).1-(physical s t e.2).1)-
    F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖
  have hsingle (e : EdgeLabel N) (he : e ∈ E) :
      IntegrableOn (g e) (Icc s.a s.b) ∧ (∫ t in Icc s.a s.b,g e t) ≤ C₂*L*b e*Δ e :=
    hint N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN)))
      s hs hδs hσs S hS back hP F hF e he (hboot' e he).1.le
  refine ⟨fun e he => (hsingle e he).1,?_⟩
  change (∑ e ∈ E,∫ t in Icc s.a s.b,g e t) ≤ C*L^K*D
  have hterm (e : EdgeLabel N) (he : e ∈ E) : Δ e ≤
      C₁*L^K₁*(D^3/r e+L*b e/u e+∑ f ∈ H e,D*b f/r e) := by
    have h := (hboot' e he).2
    change Δ e ≤ C₁*L^K₁*D^3/r e+C₁*L*b e/u e+C₁*(∑ f ∈ H e,D*b f/r e) at h
    refine h.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hpow₁ (show 0 ≤ C₁*L*b e/u e from div_nonneg (mul_nonneg (mul_nonneg hC₁.le hLp.le) (hb e)) (hu e he).le)
    have h2 := mul_le_mul_of_nonneg_left hpow₁ (mul_nonneg hC₁.le (hsum e he))
    calc
      _ ≤ C₁*L^K₁*D^3/r e + (C₁*L*b e/u e)*L^K₁ + (C₁*(∑ f ∈ H e,D*b f/r e))*L^K₁ :=
        add_le_add (add_le_add le_rfl (by simpa using h1)) (by simpa using h2)
      _ = _ := by ring
  have hP' : (∑ e ∈ E,(b e)^2/u e)+
      (∑ e ∈ E,∑ f ∈ H e,D*b e*b f/r e) ≤ Cgeom*L^Kgeom*D := hP.1
  have halg := price_sum_algebra C₀ (Cgeom*L^Kgeom*D) L D q E b r u adj hqD hD hL
    (fun e _ => hb e) hr hu (fun e _ => rfl) hu' (by simpa [H] using hP') hC₀
  have halg' : (∑ e ∈ E,b e*(D^3/r e+L*b e/u e+∑ f ∈ H e,D*b f/r e)) ≤ (1+L*(1+C₀^2*L^2))*(Cgeom*L^Kgeom*D) := by simpa [H] using halg
  have hbound : 1+L*(1+C₀^2*L^2) ≤ (2+C₀^2)*L^3 := by
    have hL3 : L ≤ L^3 := by nlinarith [sq_nonneg (L-1),mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg L)]
    have hL3' : 1 ≤ L^3 := hL.trans hL3
    nlinarith
  calc
    _ ≤ ∑ e ∈ E,C₂*L*b e*Δ e := Finset.sum_le_sum fun e he => (hsingle e he).2
    _ ≤ ∑ e ∈ E,C₂*L*b e*(C₁*L^K₁*(D^3/r e+L*b e/u e+∑ f ∈ H e,D*b f/r e)) :=
      Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hterm e he) (mul_nonneg (mul_nonneg hC₂.le hLp.le) (hb e))
    _ = (C₂*L*C₁*L^K₁)*(∑ e ∈ E,b e*(D^3/r e+L*b e/u e+∑ f ∈ H e,D*b f/r e)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ ≤ (C₂*L*C₁*L^K₁)*((1+L*(1+C₀^2*L^2))*(Cgeom*L^Kgeom*D)) :=
      mul_le_mul_of_nonneg_left halg' (by positivity)
    _ ≤ (C₂*L*C₁*L^K₁)*(((2+C₀^2)*L^3)*(Cgeom*L^Kgeom*D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound (by positivity)) (by positivity)
    _ = (C₂*C₁*(2+C₀^2)*Cgeom)*L^K*D := by
      unfold K
      rw [pow_add,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)) hD.le

end RepulsiveChaos.StepRest
