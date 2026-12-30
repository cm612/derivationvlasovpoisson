module

public import RieszChaos.ProofsB.VarSup.Average

/-! # Measurability of affinity in the full parameter sequence -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Function
open scoped ENNReal

/-- Jointly measurable particle and reference densities give a measurable affinity. -/
theorem varSup_affinity_meas {ι : Type} {ell : ℕ → ℕ} {α : ℝ}
    (S : ∀ N, ℝ → Config N → Config N)
    (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ)
    (N : ℕ) (i : ι) (t : ℝ) (hS : IsRieszParticleFlow α (S N))
    (hf : Measurable (uncurry f)) (hq : Measurable (uncurry (q N i t)))
    (hp : ∀ p z, 0 ≤ f p z) : Measurable (varSupAffinity S f q N i t) := by
  let U := VarSupParameters ell
  let F (p : U × Config N) :=
    ENNReal.ofReal (jointDensity (collisionFreeFlowModification (S N)) (f p.1) t p.2)
  let Q (p : U × Config N) := ∏ j, ENNReal.ofReal (q N i t p.1 (p.2 j))
  have hflow := measurable_collisionFreeFlowModification (S N) (-t) (hS.measurable (-t))
  have hmF : Measurable F := by
    unfold F jointDensity
    exact (Finset.measurable_prod _ fun j _ => hf.comp (measurable_fst.prodMk
      (((measurable_pi_apply j).comp hflow).comp measurable_snd))).ennreal_ofReal
  have hmQ : Measurable Q := by
    unfold Q
    exact Finset.measurable_prod _ fun j _ =>
      (hq.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).ennreal_ofReal
  let B (p : U × Config N) := ENNReal.ofReal (Real.sqrt ((F p).toReal * (Q p).toReal))
  have hmB : Measurable B :=
    (Real.continuous_sqrt.measurable.comp (hmF.ennreal_toReal.mul hmQ.ennreal_toReal)).ennreal_ofReal
  let : SigmaFinite (volume : Measure (Config N)) := sigmaFinite_volume_config N
  have he : varSupAffinity S f q N i t =
      fun p => (∫⁻ z, B (p,z) ∂(volume : Measure (Config N))).toReal := by
    funext p
    have hF : particleLaw (S N) (f p) t = volume.withDensity (fun z => F (p,z)) :=
      posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hf.of_uncurry_left (hp p) t
    have hQ : initialProductLaw (q N i t p) N = volume.withDensity (fun z => Q (p,z)) :=
      productMeasure_eq_withDensity hq.of_uncurry_left
    have hf' : Measurable (fun z => F (p,z)) := hmF.comp (measurable_const.prodMk measurable_id)
    have hq' : Measurable (fun z => Q (p,z)) := hmQ.comp (measurable_const.prodMk measurable_id)
    unfold varSupAffinity
    rw [hF, hQ, measureAffinity_withDensity volume hf' hq'
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
      (ae_of_all _ fun _ => ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)]
  rw [he]
  exact hmB.lintegral_prod_right'.ennreal_toReal

end RieszChaos.ProofsB
