module
public import RieszChaos.ProofsB.Mid.MidRawTableConditional
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
/-- Full N7 normalized distinct quadruple moment from physical
conditional columns with the exact manuscript rates. -/
theorem mid_N7_total_conditional {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (sc : MidScales) (hh : 0<sc.h N) (hr : 0<sc.r N) (hL : 0<sc.L N) (hB : 0<sc.B N) (he : 0<sc.e N)
    (V : Phase→Phase→Phase→Phase→ℝ)
    (hV : MidRegular (fun z : Fin 4→Phase=>V (z 0) (z 1) (z 2) (z 3)))
    (hc : ∀ i j k,∫ m,V i j k m ∂μ=0)
    {C : ℝ} (hC : 0≤C)
    (R₀ Ri Rj Rk Rij Rik Rjk Rijk : ℝ) (hRijk : 0≤Rijk)
    (h0 : (∫ q : Phase×Phase×Phase×Phase,V q.1 q.2.2.1 q.2.1 q.2.2.2 ^2 ∂(μ.prod (μ.prod (μ.prod μ))))≤R₀^2)
    (hi : ∀ k,∫ q : Phase×Phase,(∫ i,V i q.1 k q.2 ∂μ)^2 ∂(μ.prod μ)≤Ri^2)
    (hj : ∀ i k,∫ m,(∫ j,V i j k m ∂μ)^2 ∂μ≤Rj^2)
    (hk : ∀ i,∫ q : Phase×Phase,(∫ k,V i q.1 k q.2 ∂μ)^2 ∂(μ.prod μ)≤Rk^2)
    (hij : ∀ k,∫ m,(∫ i,∫ j,V i j k m ∂μ ∂μ)^2 ∂μ≤Rij^2)
    (hik : ∀ j,∫ m,(∫ i,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rik^2)
    (hjk : ∀ i,∫ m,(∫ j,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rjk^2)
    (hijk : ∀ i,∫ m,(∫ j,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rijk^2)
    (hRate : ∀ S∈({0,1,2}:Finset (Fin 4)).powerset,
      (if S=∅ then R₀ else if S={0} then Ri else if S={1} then Rj else if S={2} then Rk else if S={0,1} then Rij else if S={0,2} then Rik else if S={1,2} then Rjk else Rijk)^2
        ≤(C*(midKappa sc N/(N:ℝ))*midN7Table sc N S)^2) :
    (∫ Z : Config N,((((N:ℝ)^2)⁻¹)*(∑ p : Fin 4→Fin N,beTuple (fun z=>V (z 0) (z 1) (z 2) (z 3)) p Z))^2
      ∂(Measure.pi fun _ : Fin N=>μ))≤768*(C*mid2Second sc N)^2 := by
  let K (z : Fin 4→Phase) := V (z 0) (z 1) (z 2) (z 3)
  have hcenter : midP μ 3 K=0 := by
    funext z
    unfold midP K
    have h03 : (0:Fin 4)≠3 := by decide
    have h13 : (1:Fin 4)≠3 := by decide
    have h23 : (2:Fin 4)≠3 := by decide
    simp [h03,h13,h23,hc]
  have H := mid_raw_table_of_conditional (μ:=μ) V hV R₀ Ri Rj Rk Rij Rik Rjk Rijk hRijk h0 hi hj hk hij hik hjk hijk
  exact mid_N7_of_rows hN sc hh hr hL hB he K hV hcenter hC (fun S hs=>(H S hs).trans (hRate S hs))
end RieszChaos.ProofsB
