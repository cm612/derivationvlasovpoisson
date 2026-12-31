module

public import RieszChaos.ProofsB.Cut.MixJetFibre
public import RieszChaos.ProofsB.Cut.MixJetClose
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Mid.MidShiftProduct

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option maxHeartbeats 730000 in
theorem cut_mix_small_translation_pair (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {R δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ s∈profileTimeInterval D.T,∀ x x' : Pos,
      ∀ δ : Pos×Pos→Pos,Measurable δ→
      (∀ w : Pos,LipschitzWith (1/2 : ℝ≥0) (fun v=>δ (v,v+w)))→
      (∀ p,‖δ p‖≤R*(N:ℝ)^(-δ₀))→
      ∀ H : Pos×Pos→ℝ≥0∞,Measurable H→
      (∫⁻ p,H (p.1+δ p,p.2+δ p)*ENNReal.ofReal (D.F N s (x,p.1)*D.F N s (x',p.2))
        ∂((volume : Measure Pos).prod volume))≤
        32*(∫⁻ p,H p*ENNReal.ofReal (D.F N s (x,p.1)*D.F N s (x',p.2))
          ∂((volume : Measure Pos).prod volume)) := by
  have hpos (N : ℕ) (hn : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T) :
      ∀ p : Phase, 0 < D.F N s p := by
    obtain ⟨_,_,_,H,_⟩ := cut_mix_slice_ratios D hm N hn s hs
    exact H
  have hfib := cut_mix_small_translation_fibre D (cut_mix_small_translation D hm hδ₀ hR) hpos
  filter_upwards [hfib,eventually_ge_atTop (1:ℕ)] with N hfibre hn
  intro s hs x x' δ hδm hδ hunit H hH
  have hf := D.meas N hn s hs
  let g := fun p : Pos×Pos=>ENNReal.ofReal (D.F N s (x,p.1)*D.F N s (x',p.2))
  have hg : Measurable g := ((hf.comp (measurable_const.prodMk measurable_fst)).mul
    (hf.comp (measurable_const.prodMk measurable_snd))).ennreal_ofReal
  let G := fun p : Pos×Pos=>H (p.1+δ p,p.2+δ p)*g p
  have hG : Measurable G := (hH.comp ((measurable_fst.add hδm).prodMk (measurable_snd.add hδm))).mul hg
  change (∫⁻ p,G p ∂((volume : Measure Pos).prod volume))≤32*
    (∫⁻ p,H p*g p ∂((volume : Measure Pos).prod volume))
  rw [mid_velocity_shear_integral G hG, mid_velocity_shear_integral (fun p=>H p*g p) (hH.mul hg)]
  have hmeas : Measurable (fun w : Pos=>∫⁻ v : Pos,H (v,v+w)*g (v,v+w) ∂volume) :=
    Measurable.lintegral_prod_right' ((hH.mul hg).comp (measurable_snd.prodMk (measurable_snd.add measurable_fst)))
  rw [←lintegral_const_mul _ hmeas]
  apply lintegral_mono
  intro w
  let H' := fun v : Pos=>H (v,v+w)
  have hH' : Measurable H' := hH.comp (measurable_id.prodMk (measurable_id.add measurable_const))
  have Hf := hfibre s hs x x' w (fun v=>δ (v,v+w)) (hδ w) (fun v=>hunit _) H' hH'
  have he (v : Pos) : G (v,v+w)=H' (v+δ (v,v+w))*g (v,v+w) := by
    unfold G H'
    rw [show (v+w)+δ (v,v+w)=(v+δ (v,v+w))+w by abel]
  simp only [he]
  exact Hf

set_option maxHeartbeats 730000 in
theorem cut_mix_small_translation_product (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {R δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ s∈profileTimeInterval D.T,
      ∀ δ : Phase×Phase→Pos,Measurable δ→
      (∀ x x' w : Pos,LipschitzWith (1/2 : ℝ≥0) (fun v=>δ ((x,v),(x',v+w))))→
      (∀ p,‖δ p‖≤R*(N:ℝ)^(-δ₀))→
      ∀ H : Phase×Phase→ℝ≥0∞,Measurable H→
      (∫⁻ p,H ((p.1.1,p.1.2+δ p),(p.2.1,p.2.2+δ p)) ∂((vlasovMeasure (D.F N) s).prod (vlasovMeasure (D.F N) s)))≤
        32*(∫⁻ p,H p ∂((vlasovMeasure (D.F N) s).prod (vlasovMeasure (D.F N) s))) := by
  have hfib := cut_mix_small_translation_pair D hm hδ₀ hR
  filter_upwards [hfib,eventually_ge_atTop (1:ℕ)] with N hpair hn
  intro s hs δ hδm hδ hunit H hH
  have hf := D.meas N hn s hs
  obtain ⟨_,_,_,hpos,_⟩ := cut_mix_slice_ratios D hm N hn s hs
  let G₀ := fun p : Phase×Phase=>ENNReal.ofReal (D.F N s p.1*D.F N s p.2)
  have hD : Measurable G₀ := ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).ennreal_ofReal
  have hlaw : (vlasovMeasure (D.F N) s).prod (vlasovMeasure (D.F N) s)=((volume : Measure Phase).prod volume).withDensity G₀ := by
    unfold vlasovMeasure
    rw [prod_withDensity hf.ennreal_ofReal hf.ennreal_ofReal]
    congr 1
    funext p
    exact (ENNReal.ofReal_mul (hpos _).le).symm
  let G := fun p : Phase×Phase=>H ((p.1.1,p.1.2+δ p),(p.2.1,p.2.2+δ p))
  have hG : Measurable G := hH.comp ((measurable_fst.fst.prodMk (measurable_fst.snd.add hδm)).prodMk
    (measurable_snd.fst.prodMk (measurable_snd.snd.add hδm)))
  change (∫⁻ p,G p ∂((vlasovMeasure (D.F N) s).prod (vlasovMeasure (D.F N) s)))≤_
  rw [hlaw,lintegral_withDensity_eq_lintegral_mul _ hD hG,lintegral_withDensity_eq_lintegral_mul _ hD hH]
  change (∫⁻ p,G₀ p*G p ∂((volume : Measure Phase).prod volume))≤32*(∫⁻ p,G₀ p*H p ∂((volume : Measure Phase).prod volume))
  have hleft : (fun p=>G₀ p*G p)=(fun p=>G p*G₀ p) := by funext; ac_rfl
  have hright : (fun p=>G₀ p*H p)=(fun p=>H p*G₀ p) := by funext; ac_rfl
  rw [hleft,hright,mid_phase_pair_integral (fun p=>G p*G₀ p) (hG.mul hD),mid_phase_pair_integral (fun p=>H p*G₀ p) (hH.mul hD)]
  have hm (x : Pos) : Measurable (fun x' : Pos=>∫⁻ v : Pos,∫⁻ v' : Pos,H ((x,v),(x',v'))*G₀ ((x,v),(x',v')) ∂volume ∂volume) := by
    have Hm : Measurable (fun q : (Pos×Pos)×Pos=>H ((x,q.1.2),(q.1.1,q.2))*G₀ ((x,q.1.2),(q.1.1,q.2))) :=
      (hH.mul hD).comp ((measurable_const.prodMk measurable_fst.snd).prodMk (measurable_fst.fst.prodMk measurable_snd))
    exact Hm.lintegral_prod_right'.lintegral_prod_right'
  have hm' : Measurable (fun x : Pos=>∫⁻ x' : Pos,∫⁻ v : Pos,∫⁻ v' : Pos,H ((x,v),(x',v'))*G₀ ((x,v),(x',v')) ∂volume ∂volume ∂volume) := by
    have HM : Measurable (fun q : ((Pos×Pos)×Pos)×Pos=>H ((q.1.1.1,q.1.2),(q.1.1.2,q.2))*G₀ ((q.1.1.1,q.1.2),(q.1.1.2,q.2))) :=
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
  change (∫⁻ q : Pos×Pos,G ((x,q.1),(x',q.2))*G₀ ((x,q.1),(x',q.2)) ∂((volume : Measure Pos).prod volume))≤
    32*(∫⁻ q : Pos×Pos,H ((x,q.1),(x',q.2))*G₀ ((x,q.1),(x',q.2)) ∂((volume : Measure Pos).prod volume)) at H₀
  have hL : Measurable (fun q : Pos×Pos=>G ((x,q.1),(x',q.2))*G₀ ((x,q.1),(x',q.2))) := (hG.mul hD).comp hp
  have hR : Measurable (fun q : Pos×Pos=>H ((x,q.1),(x',q.2))*G₀ ((x,q.1),(x',q.2))) := (hH.mul hD).comp hp
  rw [lintegral_prod _ hL.aemeasurable,lintegral_prod _ hR.aemeasurable] at H₀
  exact H₀

end RieszChaos.ProofsB
