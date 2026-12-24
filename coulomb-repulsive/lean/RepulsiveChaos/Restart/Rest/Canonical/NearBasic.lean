module
public import RepulsiveChaos.Likelihood.Average

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

noncomputable def nearPrimitiveAbs (δ σ : ℝ) (χ : ℝ → ℝ) (N : ℕ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  |primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t z z'| +
    avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t z z'|

theorem nearForce_properties (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (N : ℕ)
    (hN : 1≤N) (hδ : 0<δ) (hσ : 0<σ) (hσ1 : σ<1) :
    Continuous (nearForce χ δ σ N) ∧ (∀ x, nearForce χ δ σ N (-x) = -nearForce χ δ σ N x) ∧
      ∃ M : ℝ, 0≤M ∧ ∀ x, ‖nearForce χ δ σ N x‖≤M := by
  have hχ' : PCRadial χ := ⟨hχ.smooth,hχ.range,hχ.inner,hχ.outer⟩
  have hε := (pc_pos_radius (δ := δ) hN).1
  obtain ⟨gc,gr,gb,-⟩ := pc_g_near hχ' hδ.le hN
  obtain ⟨h1,h2,h3⟩ := pc_kernel_props hε hσ hσ1 gc gr gb
  exact ⟨h1,h2,1/coreRadius δ N^2,by positivity,h3⟩

end RepulsiveChaos.RestartRest
