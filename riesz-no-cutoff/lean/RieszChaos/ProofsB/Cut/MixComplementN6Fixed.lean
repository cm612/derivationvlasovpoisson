module

public import RieszChaos.ProofsB.Mid.MidN6TotalActual

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 730000 in
theorem cut_mix_complement_N6_fixed {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (sourceJ : Bool) (A F g : Phase → Phase → Pos)
    (hAm : Measurable (Function.uncurry A)) (hFm : Measurable (Function.uncurry F))
    (hgm : Measurable (Function.uncurry g))
    (hgd : ∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    (hD2gm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2))
    {A₀ R E K H M : ℝ} (hA₀ : 0 ≤ A₀) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hAb : ∀ i k, ‖A i k‖ ≤ A₀) (hAc : ∀ i, (∫ k,A i k ∂μ) = 0)
    (hArI : ∀ i, Integrable (fun k => ‖A i k‖^2) μ)
    (hAr : ∀ i, ∫ k,‖A i k‖^2 ∂μ ≤ R^2)
    (hFr : ∀ i, ∫⁻ k, ENNReal.ofReal ‖F i k‖ ∂μ ≤ ENNReal.ofReal E)
    (hD1 : ∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal H)
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖≤K)
    (hDr : ∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖ ∂μ≤ENNReal.ofReal M) :
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},
      ⟪g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-g (Z i) (Z j),F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ)|
        ∂(Measure.pi fun _ : Fin N=>μ)) ≤ ENNReal.ofReal (Real.sqrt (N:ℝ)*R*H*E+E*M*R^2) := by
  let Lb := Real.sqrt (N:ℝ)*R*H*E
  let Rb := E*M*R^2/(N:ℝ)^2
  have hLb : 0 ≤ Lb := by dsimp [Lb]; positivity
  have hRb : 0 ≤ Rb := by dsimp [Rb]; positivity
  have H' := mid_N6_total_of_bounds (μ:=μ) hN A F g sourceJ hAm hFm hgm hDgm hLb hRb
    (fun i j m hij him hjm => mid_N6_grouped_linear (μ:=μ) i j m hij him hjm sourceJ A F
      (fun i j => fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2) hAm hFm hDgm
      hA₀ hR hH hE hAb hAc hAr hD1 hFr)
  have H'' := H' (fun i j m k hij him hjm hk => by
    have H := mid_N6_remainder_of_rows (μ:=μ) hN (![i,k,j,m])
      (mid_quad_injective i j m k hij him hjm hk) sourceJ A F hAm hFm hR hE hArI hAr hFr
      g hgm hgd hDgm hD2gm hK hM hDb hDr
    exact H)
  refine H''.trans_eq ?_
  congr 1
  unfold Lb Rb
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

end RieszChaos.ProofsB
