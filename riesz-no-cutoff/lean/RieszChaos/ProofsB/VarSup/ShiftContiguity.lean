module

public import RieszChaos.Main.FieldPath

/-! # Shifted mutual contiguity from mutual contiguity at time zero
(TeX 154–166) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped Topology

/-- Pulling an event at time `t` back to time `s` preserves the probability
under the particle evolution. Composition is needed only off the collision set. -/
theorem varSup_shift_event {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (s t : ℝ) (A : Set (Config N)) (hA : MeasurableSet A) :
    (particleLaw S (f 0) s).real (S (t-s) ⁻¹' A) =
      (particleLaw S (f 0) t).real A := by
  have hz : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hfin := (hf.schwartz.contDiff 0 hz).continuous.measurable
  have hfree : ∀ᵐ Z ∂initialProductLaw (f 0) N, IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro Z hZ
    by_contra hn
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hn)
  have heq : (S (t-s) ∘ S s) =ᵐ[initialProductLaw (f 0) N] S t := by
    filter_upwards [hfree] with Z hZ
    simpa only [Function.comp_apply, sub_add_cancel] using (hS.flow_add (t-s) s Z hZ).symm
  have hm : (particleLaw S (f 0) s).map (S (t-s)) = particleLaw S (f 0) t := by
    unfold particleLaw pushforwardLaw
    rw [Measure.map_map (hS.measurable _) (hS.measurable _)]
    exact Measure.map_congr heq
  rw [← hm, Measure.real, Measure.real, Measure.map_apply (hS.measurable _) hA]

/-- Conditional reduction of shifted contiguity. The only open input is
the unshifted mutual contiguity statement. The shifted law is written out
as a pushforward so that no import of the target file is needed. -/
theorem varSup_shift_contiguity
    (hmain : ∀ {α T : ℝ} {f : ℝ → Phase → ℝ},
      1 < α → α ≤ maxSubcriticalAlpha → BaseProfile α T f →
      (shortProofThreshold ≤ α → StrongProfile α T f) →
      ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow α (S N)) →
      ∀ t : ℕ → ℝ, (∀ N, t N ∈ processTimeInterval T) →
      ∀ A : (N : ℕ) → Set (Config N), (∀ N, MeasurableSet (A N)) →
      (Tendsto (fun N : ℕ => (particleLaw (S N) (f 0) (t N)).real (A N)) atTop (𝓝 0) ↔
        Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0)))
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (s t : ℕ → ℝ) (hs : ∀ N, s N ∈ processTimeInterval T)
    (ht : ∀ N, t N ∈ processTimeInterval T) (_hst : ∀ N, s N ≤ t N)
    (A : (N : ℕ) → Set (Config N)) (hA : ∀ N, MeasurableSet (A N)) :
    Tendsto (fun N : ℕ =>
      (pushforwardLaw (S N (t N - s N)) (initialProductLaw (f (s N)) N)).real (A N)) atTop (𝓝 0) ↔
    Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0) := by
  let B (N : ℕ) := S N (t N - s N) ⁻¹' A N
  have hB (N : ℕ) : MeasurableSet (B N) := (hS N).measurable _ (hA N)
  have h := hmain hα1 hαmax hbase hstrong S hS
  have heq (N : ℕ) : (pushforwardLaw (S N (t N - s N))
      (initialProductLaw (f (s N)) N)).real (A N) = (productLaw f (s N) N).real (B N) := by
    unfold pushforwardLaw Measure.real
    rw [Measure.map_apply ((hS N).measurable _) (hA N)]
    rfl
  simp_rw [heq]
  rw [← h s hs B hB]
  have hevent (N : ℕ) : (particleLaw (S N) (f 0) (s N)).real (B N) =
      (particleLaw (S N) (f 0) (t N)).real (A N) :=
    varSup_shift_event hbase (hS N) (s N) (t N) (A N) (hA N)
  simp_rw [hevent]
  exact h t ht A hA

end RieszChaos.ProofsB
