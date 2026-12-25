module

public import RieszChaos.ProofsB.Mid.MidShiftDensity
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- Translation in the second velocity followed by Fubini puts the
joint integral in common/relative velocity coordinates. -/
theorem mid_velocity_shear_integral (H : Pos×Pos→ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ p,H p ∂((volume : Measure Pos).prod volume)) =
      ∫⁻ w : Pos,∫⁻ v : Pos,H (v,v+w) ∂volume ∂volume := by
  rw [lintegral_prod H hH.aemeasurable]
  have he (v : Pos) : (∫⁻ u : Pos,H (v,u) ∂volume)=∫⁻ w : Pos,H (v,v+w) ∂volume := by
    have hm : Measurable (fun u : Pos=>H (v,u)) := hH.comp (measurable_const.prodMk measurable_id)
    have hp : MeasurePreserving (fun w : Pos=>v+w) volume volume := measurePreserving_add_left volume v
    exact (hp.lintegral_comp_emb (measurableEmbedding_addLeft v) _).symm
  simp_rw [he]
  have hh : Measurable (Function.uncurry (fun v w : Pos=>H (v,v+w))) :=
    hH.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  exact lintegral_lintegral_swap hh.aemeasurable

/-- The exact product law in both velocity variables, for fixed
positions. This is the N3 common translation used in double
projections: relative velocity is unchanged, and the single remaining
fibre is transformed at bounded cost. -/
theorem mid_common_translation_pair {α T : ℝ} {f : ℝ→Phase→ℝ}
    (h : StrongProfile α T f) :
    ∃ C : ℝ,0<C ∧ ∀ s∈profileTimeInterval T,∀ x x' : Pos,
      ∀ δ : Pos×Pos→Pos,Measurable δ→
      (∀ w : Pos,LipschitzWith (1/2 : ℝ≥0) (fun v=>δ (v,v+w)))→
      (∀ p,‖δ p‖≤1)→
      ∀ H : Pos×Pos→ℝ≥0∞,Measurable H→
      (∫⁻ p,H (p.1+δ p,p.2+δ p)*ENNReal.ofReal (f s (x,p.1)*f s (x',p.2))
        ∂((volume : Measure Pos).prod volume))≤
        ENNReal.ofReal C*(∫⁻ p,H p*ENNReal.ofReal (f s (x,p.1)*f s (x',p.2))
          ∂((volume : Measure Pos).prod volume)) := by
  obtain ⟨C,hC,hfibre⟩ := mid_common_translation_fibre h
  refine ⟨C,hC,?_⟩
  intro s hs x x' δ hδm hδ hunit H hH
  have hf := (h.schwartz.contDiff s hs).continuous.measurable
  let g := fun p : Pos×Pos=>ENNReal.ofReal (f s (x,p.1)*f s (x',p.2))
  have hg : Measurable g := ((hf.comp (measurable_const.prodMk measurable_fst)).mul
    (hf.comp (measurable_const.prodMk measurable_snd))).ennreal_ofReal
  let G := fun p : Pos×Pos=>H (p.1+δ p,p.2+δ p)*g p
  have hG : Measurable G := (hH.comp ((measurable_fst.add hδm).prodMk (measurable_snd.add hδm))).mul hg
  change (∫⁻ p,G p ∂((volume : Measure Pos).prod volume))≤ENNReal.ofReal C*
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

end RieszChaos.ProofsB
