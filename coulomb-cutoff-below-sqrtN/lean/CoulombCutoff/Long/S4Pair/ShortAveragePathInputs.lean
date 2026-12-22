module

public import CoulombCutoff.Long.S4Pair.AssemblyAuxFixed
public import CoulombCutoff.Long.S4Pair.AssemblyAuxFlow

/-! Joint path regularity for both sides of the short-average split.
The polynomial bound does not depend on the cutoff-near branch. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

theorem shortAvg_ae_path_inputs {N : ℕ} (e : PairEnv) {Cb cc T M : ℝ}
    (hCb : 0 ≤ Cb) {tl Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow e.Kε Φ) (hc : Continuous (Function.uncurry Φ))
    (hmp : ∀ t, MeasurePreserving (Φ t) volume volume)
    (hF : Continuous (particleField e.Kε : Config N → Config N))
    (hg : ∀ s t Z, Φ (s + t) Z = Φ s (Φ t Z))
    (htl : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => tl q.1 q.2))
    (hdiff : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))),
      DifferentiableAt ℝ (fun q : ℝ × Config N => e.Pfull N tl q.1 q.2) p)
    (hbd : ∀ Z₀ : Config N, ∀ G : Finset (Fin N), ∀ t ∈ Ioo (0 : ℝ) T, ∀ q : ℝ,
      HasDerivAt (fun s => e.Pfull N tl s (Φ s Z₀)) q t →
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t →
        |q| + e.Rlong Cb N t (tl t (Φ t Z₀))
          (fun i => e.eVelPath (fun s => tl s (Φ s Z₀)) t i) G ≤ M)
    (hX : ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      e.CutoffNear Cb cc N Φ t (Φ t Z₀) → e.ExtraDiff N t (tl t (Φ t Z₀)))
    {μ : Measure (Config N)} (hμ : μ ≪ volume) :
    ∀ᵐ Z₀ ∂μ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      (t, Φ t Z₀) ∈ e.regSet Cb cc N T M tl Φ ∧
      ∀ G : Finset (Fin N), e.Rlong Cb N t (tl t (Φ t Z₀))
        (fun i => e.eVelPath (fun s => tl s (Φ s Z₀)) t i) G ≤ M := by
  have hqbd : ∀ Z₀ : Config N, ∀ t ∈ Ioo (0 : ℝ) T, ∀ q : ℝ,
      HasDerivAt (fun s => e.Pfull N tl s (Φ s Z₀)) q t →
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t → |q| ≤ M := by
    intro Z₀ t ht q hq hd
    have hh := hbd Z₀ ∅ t ht q hq hd
    have hn := Rlong_nonneg e hCb N t (tl t (Φ t Z₀))
      (fun i => e.eVelPath (fun s => tl s (Φ s Z₀)) t i) ∅
    linarith
  have hreg := ae_traj_regSet e hΦ hc hmp hF hg htl hdiff hqbd hX
  have hpath := ae_traj_regular_basic hΦ hc hmp hF htl hdiff hqbd
  apply hμ.ae_le
  filter_upwards [hreg, hpath] with Z₀ hr hp
  filter_upwards [hr, hp, ae_restrict_mem measurableSet_Ioo] with t hrt hpt ht
  refine ⟨hrt, fun G => ?_⟩
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd Z₀ G t ht _ hpt.2.2.2 hpt.2.2.1)

end CoulombCutoff

