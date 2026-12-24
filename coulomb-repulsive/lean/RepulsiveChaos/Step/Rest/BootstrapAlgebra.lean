module
public import RepulsiveChaos.Step.Rest.EdgePrices

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Once the Duhamel bound has been obtained up to a first exit, the
prices make each of its three terms uniformly small. -/
theorem bootstrap_rhs_small (δ T pad Cdata cdata Cgeom C : ℝ) (Kgeom K : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hgeom : 0 < Cgeom) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ →
      ∀ S : Finset (Fin N),SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool,EdgePrices s S back Cgeom Kgeom →
      ∀ e ∈ internalEdges s S,
        C*logScale N^K*(spacingD N)^3/edgeRadius s back e+
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e+
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
             spacingD N*edgeImpulse s back f/edgeRadius s back e) ≤ 1/4 := by
  obtain ⟨C',hC',N₁,hprice⟩ := edge_price_consequences δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  let Cmax := C*(1+C')
  have hCmax : C ≤ Cmax := by dsimp [Cmax]; nlinarith [mul_nonneg hC.le hC'.le]
  obtain ⟨N₂,hscale⟩ := relative_scale_facts δ hδ hδ' Cmax K
  refine ⟨max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs S hS back hP e he
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hcore : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hlik : 0 < likelihoodScale δ N := by unfold likelihoodScale; positivity
  have hL := step_logScale_one_le hN2
  have hLp : 0 < logScale N := by linarith
  have ht := step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne
  have hr : coreRadius δ N ≤ edgeRadius s back e := hδs ▸ ht.2.1
  have hrp := hcore.trans_le hr
  have hu := ht.2.2.1
  have hb := edgeImpulse_nn s back e
  obtain ⟨hp,_,hrest⟩ := hprice N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S hS back hP e he
  obtain ⟨h1,h2,_,h3⟩ := hscale N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hA : C*logScale N^K*(spacingD N)^3/edgeRadius s back e ≤ 1/16 := by
    calc
      _ ≤ C*logScale N^K*(spacingD N)^3/coreRadius δ N := div_le_div_of_nonneg_left (by positivity) hcore hr
      _ ≤ Cmax*logScale N^K*(spacingD N)^3/coreRadius δ N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax (by positivity)) (by positivity)) hcore.le
      _ ≤ _ := h1
  have huu : coreRadius δ N/spacingD N ≤ edgeSpeed s back e :=
    (div_le_div_of_nonneg_right hr hD.le).trans (le_max_right _ _)
  have hb' : edgeImpulse s back e/edgeSpeed s back e ≤ Real.sqrt (spacingD N/(likelihoodScale δ N*(coreRadius δ N/spacingD N))) := by
    calc
      _ ≤ Real.sqrt (spacingD N*edgeSpeed s back e/likelihoodScale δ N)/edgeSpeed s back e :=
        div_le_div_of_nonneg_right hp hu.le
      _ = Real.sqrt (spacingD N/(likelihoodScale δ N*edgeSpeed s back e)) := by
        nth_rw 2 [← Real.sqrt_sq hu.le]
        rw [← Real.sqrt_div (by positivity)]
        congr 1
        field_simp [hu.ne',hlik.ne']
      _ ≤ _ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hD.le (mul_pos hlik (div_pos hcore hD))
        (mul_le_mul_of_nonneg_left huu hlik.le))
  have hB : C*logScale N*edgeImpulse s back e/edgeSpeed s back e ≤ 1/16 := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax hLp.le) (Real.sqrt_nonneg _)).trans h2
  have hCrest : C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
             spacingD N*edgeImpulse s back f/edgeRadius s back e) ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_left hrest hC.le).trans ?_
    have hh : C*C' ≤ Cmax := by dsimp [Cmax]; linarith
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    have hL2 : 1 ≤ logScale N^2 := by nlinarith
    calc
      _ ≤ Cmax*(logScale N^2)*(logScale N)^(-8:ℝ) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ Cmax) hL2) (by positivity)
      _ ≤ _ := h3
  linarith

end RepulsiveChaos.StepRest
