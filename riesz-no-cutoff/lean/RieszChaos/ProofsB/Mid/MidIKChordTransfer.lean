module
public import RieszChaos.ProofsB.Mid.MidChordLIntegral
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Transfer a force-weighted quadratic chord using the common velocity
translation. The force norm depends on position only (or is constant),
so it is unchanged. The same common-change cost and squared majorant
work uniformly over the chord. -/
theorem mid_ik_chord_transfer {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (A : Phase→Phase→Pos) (M : Phase×Phase→ℝ) (D F : Phase→ℝ) (R : Phase×Phase→ℝ)
    (hAm : Measurable (Function.uncurry A)) (hMm : Measurable M)
    (hDm : Measurable D) (hFm : Measurable F)
    (hD0 : ∀ i,0≤D i) (hF0 : ∀ i,0≤F i)
    {K E : ℝ} (hK : 0≤K) (hE : 0≤E) (hDb : ∀ i,D i≤K)
    (hFv : ∀ x v w : Pos,F (x,v)=F (x,w))
    (hcost : ∀ l∈Ioc (0:ℝ) 1,∀ H : Phase×Phase→ℝ≥0∞,Measurable H→
      (∫⁻ q,H ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)) ∂(μ.prod μ))≤
        ENNReal.ofReal E*(∫⁻ q,H q ∂(μ.prod μ)))
    (hmajor : ∀ l∈Ioc (0:ℝ) 1,∀ q : Phase×Phase,
      ‖A q.1 q.2‖^2≤(M ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)))^2)
    (hR : ∀ q,|R q|≤((N:ℝ)⁻¹)^2*‖A q.1 q.2‖^2*F q.1*(∫ l in (0:ℝ)..1,D (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2))) :
    (∫⁻ q,ENNReal.ofReal |R q| ∂(μ.prod μ))≤
      ENNReal.ofReal (((N:ℝ)⁻¹)^2*E)*(∫⁻ q,ENNReal.ofReal (M q^2*F q.1*D q.1) ∂(μ.prod μ)) := by
  let W (q : Phase×Phase) := ((N:ℝ)⁻¹)^2*‖A q.1 q.2‖^2*F q.1
  let G (l : ℝ) (q : Phase×Phase) := D (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2)
  let H (q : Phase×Phase) := ENNReal.ofReal (M q^2*F q.1*D q.1)
  have hWm : Measurable W := (hAm.norm.pow_const 2).const_mul _ |>.mul (hFm.comp measurable_fst)
  have hGm : Measurable (Function.uncurry G) := by
    have hm : Measurable (fun q : ℝ×(Phase×Phase)=>(q.2.1.1,q.2.1.2+(q.1/(N:ℝ))•A q.2.1 q.2.2)) :=
      measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.add ((measurable_fst.div_const _).smul (hAm.comp measurable_snd)))
    exact hDm.comp hm
  have hHm : Measurable H := ((hMm.pow_const 2).mul (hFm.comp measurable_fst) |>.mul (hDm.comp measurable_fst)).ennreal_ofReal
  have hrow (l : ℝ) (hl : l∈Ioc (0:ℝ) 1) :
      (∫⁻ q,ENNReal.ofReal (W q*G l q) ∂(μ.prod μ))≤ENNReal.ofReal (((N:ℝ)⁻¹)^2*E)*(∫⁻ q,H q ∂(μ.prod μ)) := by
    have hp (q : Phase×Phase) : W q*G l q ≤ ((N:ℝ)⁻¹)^2*(M ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)))^2*
      F (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2)*D (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2) := by
        unfold W G
        rw [hFv q.1.1 (q.1.2+(l/(N:ℝ))•A q.1 q.2) q.1.2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmajor l hl q) (sq_nonneg _)) (hF0 _)) (hD0 _)
    refine (lintegral_mono (fun q=>ENNReal.ofReal_le_ofReal (hp q))).trans ?_
    have he (q : Phase×Phase) : ENNReal.ofReal (((N:ℝ)⁻¹)^2*(M ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)))^2*
      F (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2)*D (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2))=
      ENNReal.ofReal (((N:ℝ)⁻¹)^2)*H ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)) := by
        unfold H
        rw [←ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
    simp_rw [he]
    have hshift : Measurable (fun q : Phase×Phase=>((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2))) :=
      (measurable_fst.fst.prodMk (measurable_fst.snd.add ((measurable_const (a:=l/(N:ℝ))).smul hAm))).prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.add ((measurable_const (a:=l/(N:ℝ))).smul hAm)))
    have hH' : Measurable (fun q : Phase×Phase=>H ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2))) := hHm.comp hshift
    rw [lintegral_const_mul _ hH']
    exact (mul_le_mul_of_nonneg_left (hcost l hl H hHm) bot_le).trans_eq (by rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)])
  exact (lintegral_mono (fun q=>ENNReal.ofReal_le_ofReal (hR q))).trans
    (mid_chord_lintegral_bound W G hWm hGm (fun q=>by unfold W; positivity [hF0 q.1]) (fun _ _=>hD0 _) hK (fun _ _=>hDb _) _ hrow)
end RieszChaos.ProofsB
