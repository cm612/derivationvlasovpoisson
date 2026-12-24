module
public import RepulsiveChaos.Step.Rest.PriceCoverage
public import RepulsiveChaos.Step.Rest.PriceProductBudgets

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Finish GT7 for one launch direction using the two P1 budgets, with
explicit constants and fixed exponent before the configuration. -/
theorem edge_prices_direction {N J : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (S : Finset (Fin N)) (Cgeom : ℝ) (Kgeom : ℕ)
    (hC : 0<Cgeom) (hS : SmallStepPreGeometry s S Cgeom Kgeom)
    (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ)
    (hUs : ∀ k z z',U k z z'=U k z' z)
    (hU : ∀ k z z',0≤U k z z' ∧ U k z z'≤1) (hW0 : ∀ z z',0≤W z z' ∧ W z z'≤1)
    (hW : W=ballInd ((1+4*Cgeom)*spacingD N*logScale N))
    (back : Bool) (hJ : (J:ℝ)≤5*logScale N) (B CV CB : ℝ) (hB : 0<B) (hCV : 0≤CV) (hCB : 0≤CB)
    (hBin : ∀ e∈internalEdges s S,∃ k,EdgeBinWitness s A U back e k)
    (hTestV : TupleBudget priceSupport (fun a => priceValue s.δ N A U W a (physical s (stepLaunch s back)))
      (CV*logScale N^14*spacingD N) ⌈(B+4)*likelihoodScale s.δ N⌉₊ 4)
    (hTestB : TupleBudget priceSupport (fun a => priceBadFlag s.δ N A U W a (physical s (stepLaunch s back)))
      (CB*logScale N^33*likelihoodScale s.δ N) ⌈(B+4)*likelihoodScale s.δ N⌉₊ 4) :
    let Cdel := Cgeom*(2*Real.exp 1*CB+8*(B+5))
    let Csum := 2*Real.exp 1*CV+8*(B+5)*(25*Cgeom^2+625*Cgeom^3+625*Cgeom^4)
    let C := 1+max Cdel Csum
    ∃ S' : Finset (Fin N), S'⊆S ∧ WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
      ((S.card-S'.card:ℕ):ℝ)≤C*logScale N^34*likelihoodScale s.δ N ∧
      EdgePrices s S' back C 34 := by
  intro Cdel Csum C
  let p := likelihoodScale s.δ N
  let L := logScale N
  let D := spacingD N
  let n := ⌈(B+4)*p⌉₊
  have hL : 1≤L := step_logScale_one_le hs.1
  have hL0 : 0≤L := by linarith
  have hD : 0<D := spacingD_pos (by have := hs.1;omega)
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by have := hs.1;omega))
    (by linarith [hs.2.2.1])
  have hpp : 0<p := by linarith
  have hn : (n:ℝ)≤(B+5)*p := by
    have h := Nat.ceil_lt_add_one (show 0≤(B+4)*p by positivity)
    unfold n
    nlinarith
  have hCd : 0≤Cdel := by unfold Cdel;positivity
  have hCs : 0≤Csum := by unfold Csum;positivity
  have hCdel : Cdel≤C := by unfold C;linarith [le_max_left Cdel Csum]
  have hCsum : Csum≤C := by unfold C;linarith [le_max_right Cdel Csum]
  obtain ⟨S',hsub,hwhole,hcount,hgood,hsum⟩ :=
    active_price_select s S Cgeom Kgeom hC hs.1 hJ hS A U W hU hW0 back _ _ n hTestV hTestB
  have hpre := pregeometry_restrict s S S' Cgeom Kgeom hsub hwhole hS
  have hcount' : ((S.card-S'.card:ℕ):ℝ)≤C*L^34*p := by
    refine hcount.trans ?_
    change Cgeom*L*(2*Real.exp 1*(CB*L^33*p)+8*(n:ℝ))≤_
    have hL33 : 1≤L^33 := one_le_pow₀ hL
    calc
      _ ≤ Cgeom*L*(2*Real.exp 1*(CB*L^33*p)+8*((B+5)*p)) := by gcongr
      _ ≤ Cdel*L^34*p := by
        unfold Cdel
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right hL33 (show 0≤Cgeom*L*8*(B+5)*p by positivity)]
      _ ≤ _ := by gcongr
  have hsum' : (∑ a∈activePriceTuples s S' A U W back,priceCoeff s.δ N a)≤C*L^34*D := by
    rw [active_price_restrict s S S' hsub A U W back]
    refine hsum.trans ?_
    change 2*Real.exp 1*(CV*L^14*D)+8*(n:ℝ)*(((25*Cgeom^2+625*Cgeom^3+625*Cgeom^4)*L^8)*(D/p))≤_
    have hmul : 8*(n:ℝ)*(((25*Cgeom^2+625*Cgeom^3+625*Cgeom^4)*L^8)*(D/p))≤
        8*(B+5)*(25*Cgeom^2+625*Cgeom^3+625*Cgeom^4)*L^8*D := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num))
        (by positivity : 0≤((25*Cgeom^2+625*Cgeom^3+625*Cgeom^4)*L^8)*(D/p))).trans_eq ?_
      field_simp
    have hL8 : L^8≤L^14 := pow_le_pow_right₀ hL (by decide)
    have hL14 : L^14≤L^34 := pow_le_pow_right₀ hL (by decide)
    calc
      _ ≤ Csum*L^14*D := by
        unfold Csum
        have hh := mul_le_mul_of_nonneg_right hL8 (show 0≤8*(B+5)*(25*Cgeom^2+625*Cgeom^3+625*Cgeom^4)*D by positivity)
        nlinarith
      _ ≤ _ := by gcongr
  refine ⟨S',hsub,hwhole,hcount',?_⟩
  exact prices_from_witnesses T pad Cd cd s hs S' Cgeom Kgeom hC hpre A U W hUs hW back
    (fun e he => hBin e (internalEdges_mono s hsub he)) C 34
    (fun a ha => by
      rw [active_price_restrict s S S' hsub A U W back] at ha
      exact hgood a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2) hsum'

end RepulsiveChaos.StepRest
