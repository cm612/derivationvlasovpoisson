module

public import RieszChaos.Main.FieldPath
public import RieszChaos.ProofsB.VarSup.BlockFlow
public import RieszChaos.ProofsB.VarSup.BlockIndices
public import RieszChaos.ProofsB.VarSup.BlockProduct

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- Every injective coordinate block has the same particle marginal as the first block. -/
theorem varSup_block_marginal {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : 1 < α) {N k : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (t : ℝ)
    (hk : k ≤ N) (e : Fin k ↪ Fin N) :
    (particleLaw S (f 0) t).map (fun Z => Z ∘ e) = marginalLaw S (f 0) t k hk := by
  obtain ⟨π, hπ⟩ := varSup_block_extend hk e
  let μ := initialProductLaw (f 0) N
  let g : Config N → Config N := fun Z => Z ∘ π
  let p : Config N → Config k := fun Z => Z ∘ Fin.castLE hk
  have hp : Measurable p := measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castLE hk i)
  have he : Measurable (fun Z : Config N => Z ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  haveI : IsProbabilityMeasure (oneParticleMeasure (f 0)) := isProbabilityMeasure_vlasovMeasure_zero hf
  have hg : MeasurePreserving g μ μ :=
    varSup_block_project (oneParticleMeasure (f 0)) π.toEmbedding
  have hzero : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hfin : Measurable (f 0) := (hf.schwartz.contDiff 0 hzero).continuous.measurable
  have hfree : ∀ᵐ Z ∂μ, IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro Z hZ
    by_contra hn
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hn)
  have hcomm : (fun Z : Config N => S t Z ∘ e) =ᵐ[μ] ((p ∘ S t) ∘ g) := by
    filter_upwards [hfree] with Z hZ
    funext i
    change S t Z (e i) = S t (Z ∘ π) (Fin.castLE hk i)
    rw [varSup_block_flow ha hN hS π t hZ]
    change S t Z (e i) = S t Z (π (Fin.castLE hk i))
    rw [hπ]
  change (μ.map (S t)).map (fun Z : Config N => Z ∘ e) = (μ.map (S t)).map p
  calc
    _ = μ.map (fun Z : Config N => S t Z ∘ e) := Measure.map_map he (hS.measurable t)
    _ = μ.map ((p ∘ S t) ∘ g) := Measure.map_congr hcomm
    _ = (μ.map g).map (p ∘ S t) := (Measure.map_map (hp.comp (hS.measurable t)) hg.measurable).symm
    _ = (μ.map (S t)).map p := by
      rw [hg.map_eq, Measure.map_map hp (hS.measurable t)]

end RieszChaos.ProofsB
