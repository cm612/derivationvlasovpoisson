module

public import RieszChaos.ProofsB.Mid.MidShiftPair

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- Reorder the four factors of phase-pair Lebesgue measure so both
positions are frozen before the two velocities are integrated. -/
theorem mid_phase_pair_integral (F : Phase×Phase→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p,F p ∂((volume : Measure Phase).prod volume))=
      ∫⁻ x : Pos,∫⁻ x' : Pos,∫⁻ v : Pos,∫⁻ v' : Pos,F ((x,v),(x',v')) ∂volume ∂volume ∂volume ∂volume := by
  rw [lintegral_prod F hF.aemeasurable]
  have hf (z : Phase) : Measurable (fun z' : Phase=>F (z,z')) := hF.comp (measurable_const.prodMk measurable_id)
  have he (z : Phase) : (∫⁻ z',F (z,z') ∂volume)=∫⁻ x' : Pos,∫⁻ v' : Pos,F (z,(x',v')) ∂volume ∂volume := by
    rw [Measure.volume_eq_prod Pos Pos,lintegral_prod _ (hf z).aemeasurable]
  have hm : Measurable (fun z : Phase=>∫⁻ z',F (z,z') ∂volume) := hF.lintegral_prod_right'
  have hm' : Measurable (fun z : Phase=>∫⁻ x' : Pos,∫⁻ v' : Pos,F (z,(x',v')) ∂volume ∂volume) := by
    convert hm using 1
    funext z
    exact (he z).symm
  simp_rw [he]
  rw [Measure.volume_eq_prod Pos Pos,lintegral_prod _ hm'.aemeasurable]
  apply lintegral_congr
  intro x
  have hswap : Measurable (fun q : Pos×Pos=>∫⁻ v' : Pos,F ((x,q.1),(q.2,v')) ∂volume) := by
    have H : Measurable (fun p : (Pos×Pos)×Pos=>F ((x,p.1.1),(p.1.2,p.2))) :=
      hF.comp (((measurable_const.prodMk measurable_fst.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
    exact H.lintegral_prod_right'
  exact lintegral_lintegral_swap hswap.aemeasurable

/-- N3 change of variables in the actual product reference law.
A shift depending on the two full phase marks is allowed. The
Lipschitz smallness is needed only in the common velocity with
relative velocity and positions held fixed. -/
theorem mid_common_translation_product {α T : ℝ} {f : ℝ→Phase→ℝ}
    (h : StrongProfile α T f) :
    ∃ C : ℝ,0<C ∧ ∀ s∈profileTimeInterval T,
      ∀ δ : Phase×Phase→Pos,Measurable δ→
      (∀ x x' w : Pos,LipschitzWith (1/2 : ℝ≥0) (fun v=>δ ((x,v),(x',v+w))))→
      (∀ p,‖δ p‖≤1)→
      ∀ H : Phase×Phase→ℝ≥0∞,Measurable H→
      (∫⁻ p,H ((p.1.1,p.1.2+δ p),(p.2.1,p.2.2+δ p)) ∂((vlasovMeasure f s).prod (vlasovMeasure f s)))≤
        ENNReal.ofReal C*(∫⁻ p,H p ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) := by
  obtain ⟨C,hC,hpair⟩ := mid_common_translation_pair h
  refine ⟨C,hC,?_⟩
  intro s hs δ hδm hδ hunit H hH
  have hf : Measurable (f s) := (h.schwartz.contDiff s hs).continuous.measurable
  let D := fun p : Phase×Phase=>ENNReal.ofReal (f s p.1*f s p.2)
  have hD : Measurable D := ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).ennreal_ofReal
  have hlaw : (vlasovMeasure f s).prod (vlasovMeasure f s)=((volume : Measure Phase).prod volume).withDensity D := by
    unfold vlasovMeasure
    rw [prod_withDensity hf.ennreal_ofReal hf.ennreal_ofReal]
    congr 1
    funext p
    exact (ENNReal.ofReal_mul (h.positive s hs _).le).symm
  let G := fun p : Phase×Phase=>H ((p.1.1,p.1.2+δ p),(p.2.1,p.2.2+δ p))
  have hG : Measurable G := hH.comp ((measurable_fst.fst.prodMk (measurable_fst.snd.add hδm)).prodMk
    (measurable_snd.fst.prodMk (measurable_snd.snd.add hδm)))
  change (∫⁻ p,G p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)))≤_
  rw [hlaw,lintegral_withDensity_eq_lintegral_mul _ hD hG,lintegral_withDensity_eq_lintegral_mul _ hD hH]
  change (∫⁻ p,D p*G p ∂((volume : Measure Phase).prod volume))≤ENNReal.ofReal C*(∫⁻ p,D p*H p ∂((volume : Measure Phase).prod volume))
  have hleft : (fun p=>D p*G p)=(fun p=>G p*D p) := by funext; ac_rfl
  have hright : (fun p=>D p*H p)=(fun p=>H p*D p) := by funext; ac_rfl
  rw [hleft,hright,mid_phase_pair_integral (fun p=>G p*D p) (hG.mul hD),mid_phase_pair_integral (fun p=>H p*D p) (hH.mul hD)]
  have hm (x : Pos) : Measurable (fun x' : Pos=>∫⁻ v : Pos,∫⁻ v' : Pos,H ((x,v),(x',v'))*D ((x,v),(x',v')) ∂volume ∂volume) := by
    have Hm : Measurable (fun q : (Pos×Pos)×Pos=>H ((x,q.1.2),(q.1.1,q.2))*D ((x,q.1.2),(q.1.1,q.2))) :=
      (hH.mul hD).comp ((measurable_const.prodMk measurable_fst.snd).prodMk (measurable_fst.fst.prodMk measurable_snd))
    exact Hm.lintegral_prod_right'.lintegral_prod_right'
  have hm' : Measurable (fun x : Pos=>∫⁻ x' : Pos,∫⁻ v : Pos,∫⁻ v' : Pos,H ((x,v),(x',v'))*D ((x,v),(x',v')) ∂volume ∂volume ∂volume) := by
    have HM : Measurable (fun q : ((Pos×Pos)×Pos)×Pos=>H ((q.1.1.1,q.1.2),(q.1.1.2,q.2))*D ((q.1.1.1,q.1.2),(q.1.1.2,q.2))) :=
      (hH.mul hD).comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk
        (measurable_fst.fst.snd.prodMk measurable_snd))
    exact HM.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'
  rw [←lintegral_const_mul _ hm']
  apply lintegral_mono
  intro x
  dsimp only
  rw [←lintegral_const_mul _ (hm x)]
  apply lintegral_mono
  intro x'
  let δ' := fun q : Pos×Pos=>δ ((x,q.1),(x',q.2))
  let H' := fun q : Pos×Pos=>H ((x,q.1),(x',q.2))
  have hp : Measurable (fun q : Pos×Pos=>((x,q.1),(x',q.2))) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have H₀ := hpair s hs x x' δ' (hδm.comp hp) (fun w=>hδ x x' w) (fun p=>hunit _) H' (hH.comp hp)
  change (∫⁻ q : Pos×Pos,G ((x,q.1),(x',q.2))*D ((x,q.1),(x',q.2)) ∂((volume : Measure Pos).prod volume))≤
    ENNReal.ofReal C*(∫⁻ q : Pos×Pos,H ((x,q.1),(x',q.2))*D ((x,q.1),(x',q.2)) ∂((volume : Measure Pos).prod volume)) at H₀
  have hL : Measurable (fun q : Pos×Pos=>G ((x,q.1),(x',q.2))*D ((x,q.1),(x',q.2))) := (hG.mul hD).comp hp
  have hR : Measurable (fun q : Pos×Pos=>H ((x,q.1),(x',q.2))*D ((x,q.1),(x',q.2))) := (hH.mul hD).comp hp
  rw [lintegral_prod _ hL.aemeasurable,lintegral_prod _ hR.aemeasurable] at H₀
  exact H₀

end RieszChaos.ProofsB
