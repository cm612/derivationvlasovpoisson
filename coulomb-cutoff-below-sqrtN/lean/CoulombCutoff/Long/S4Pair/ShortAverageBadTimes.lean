module

public import CoulombCutoff.Long.S4Pair.ShortAverageMeasureCore
public import CoulombCutoff.Long.S4Pair.AssemblyAuxFlow
public import CoulombCutoff.Long.S2Law.DeductionAux4

/-! The bad-time contribution to the short remainder. A polynomial bound
is needed only almost everywhere along a path, not at a nondifferentiability time. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- A locally Lipschitz space-time observable is differentiable a.e. on each
particle path, with no almost-everywhere qualification on the initial mark. -/
theorem shortAvg_path_ae_diff {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (hc : Continuous (Function.uncurry Φ))
    (hF : Continuous (particleField Kε : Config N → Config N)) {T : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : ℝ × Config N → E)
    (hP : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N))) P)
    (Z₀ : Config N) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      DifferentiableAt ℝ (fun s => P (s, Φ s Z₀)) t := by
  obtain ⟨R, -, K, -, hγ⟩ := flow_traj_lipschitz hF hΦ hc T Z₀
  let γ : ℝ → ℝ × Config N := fun t => (t, Φ t Z₀)
  have hcpt : IsCompact (γ '' Icc (0 : ℝ) T) :=
    isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hsub : γ '' Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨ht, mem_univ _⟩
  obtain ⟨L, hL⟩ := (hP.mono hsub).exists_lipschitzOnWith_of_compact hcpt
  have hcomp : LipschitzOnWith (L * K) (fun s => P (s, Φ s Z₀)) (Icc (0 : ℝ) T) :=
    LipschitzOnWith.comp hL hγ (mapsTo_image γ _)
  have hR := hcomp.ae_differentiableWithinAt_of_mem (μ := (volume : Measure ℝ))
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hR] with t ht htI
  exact (ht (Ioo_subset_Icc_self htI)).differentiableAt (Icc_mem_nhds htI.1 htI.2)

/-- Discard the derivative of the correction from its joint bound with the
remainder. Both derivatives needed to do so exist a.e. on every particle
trajectory; no initial-law estimate is lost. The row selector is arbitrary
and need not be measurable for this step. -/
theorem shortAvg_Rlong_ae {N : ℕ} (e : PairEnv) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow e.Kε Φ) (hc : Continuous (Function.uncurry Φ))
    (hF : Continuous (particleField e.Kε : Config N → Config N)) {Cb T M : ℝ}
    {tl : ℝ → Config N → Config N}
    (htl : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => tl q.1 q.2))
    (hP : LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => e.Pfull N tl q.1 q.2))
    (hbd : ∀ Z₀ : Config N, ∀ G : Finset (Fin N), ∀ t ∈ Ioo (0 : ℝ) T, ∀ q : ℝ,
      HasDerivAt (fun s => e.Pfull N tl s (Φ s Z₀)) q t →
      DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t →
      |q| + e.Rlong Cb N t (tl t (Φ t Z₀)) (e.eVelPath (fun s => tl s (Φ s Z₀)) t) G ≤ M)
    (Z₀ : Config N) (G : ℝ → Finset (Fin N)) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      e.Rlong Cb N t (tl t (Φ t Z₀)) (e.eVelPath (fun s => tl s (Φ s Z₀)) t) (G t) ≤ M := by
  have htl' := shortAvg_path_ae_diff hΦ hc hF _ htl Z₀
  have hP' := shortAvg_path_ae_diff hΦ hc hF _ hP Z₀
  filter_upwards [htl', hP', ae_restrict_mem measurableSet_Ioo] with t ht hp hI
  have H := hbd Z₀ (G t) t hI _ hp.hasDerivAt ht
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans H

/-- An occupation failure at any time before the tracking stop is already
charged to the initial reference-path exceptional set, not to the
exponentially short fixed-time bad set. -/
theorem shortAvg_stopped_occupation {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {C₁ Cs D : ℝ} (hC₁ : 0 < C₁) (hCs : 0 < Cs) (hD : 0 < D) :
    ∃ C₂ CD : ℝ, ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ Φ : ℝ → Config N → Config N,
        initialLaw fin N {Z₀ | ∃ t ∈ Icc (0 : ℝ) T,
          (∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ¬ OccupationCondition β C₁ C₂ (Φ t Z₀)} ≤ ENNReal.ofReal (CD * (N : ℝ)^(-D)) := by
  have hω : ω ∈ ({1, -1} : Set ℝ) := by simpa using hP.ω_mem
  obtain ⟨C₂, CD, hOcc⟩ := occupation_prob_le ω hω T hP.T_pos β hP.β_mem W n fin
    hP.datum (C₁ + Cs) D (add_pos hC₁ hCs) hD
  obtain ⟨N₀, C₂', hNear⟩ := occupation_of_near hP.β_mem C₁ Cs C₂
  refine ⟨C₂', CD, N₀, fun f φ N Kε ob hS hN Φ => ?_⟩
  refine (measure_mono ?_).trans (hOcc f hS.sol hS.init φ hS.char N hS.two_le)
  rintro Z₀ ⟨t, ht, htrack, hbad⟩
  exact ⟨t, ht, fun ho => hbad (hNear N hN (Φ t Z₀) (fun i => φ t 0 (Z₀ i)) ho htrack)⟩


end CoulombCutoff

