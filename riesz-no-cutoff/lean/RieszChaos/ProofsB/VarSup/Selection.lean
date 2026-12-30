module

public import RieszChaos.ProofsB.VarSup.Scale
public import RieszChaos.ProofsB.VarSup.Grid
public import RieszChaos.ProofsB.VarSup.BadGrid
public import RieszChaos.ProofsB.VarSup.Eventually
public import RieszChaos.ProofsB.VarSup.Interpolate

/-! # Simultaneous fixed-data extraction from the supercritical mean affinity -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable def varSupThreshold (c : ℝ) (N : ℕ) : ℝ :=
  Real.exp (c * (Real.log (N:ℝ) / Real.log (2 + Real.log (N:ℝ))))

variable {Ω ι : Type} [MeasurableSpace Ω] [Finite ι]
  {T c d A B : ℝ}

private theorem grid_loss (hT : 0 < T) (hc : 0 < c) (hd : c < d)
    (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ g : Finset ℝ,
      (g.card : ℝ) ≤ (T+2)*N*Real.exp (8*varSupThreshold c N) →
      (g.card : ℝ)*Real.exp (3*varSupThreshold c N) *
        (A * Real.exp (-B*varSupThreshold d N)) ≤ ((N:ℝ)^2)⁻¹ := by
  filter_upwards [varSup_scale hc hd (show 0 < (T+2)*A by positivity) hB] with N h
  intro g hg
  refine le_trans ?_ h
  calc
    _ ≤ (T+2)*N*Real.exp (8*varSupThreshold c N)*Real.exp (3*varSupThreshold c N) *
        (A * Real.exp (-B*varSupThreshold d N)) := by gcongr
    _ = (T+2)*A*N*Real.exp (11*varSupThreshold c N)*Real.exp (-B*varSupThreshold d N) := by
        rw [show 11*varSupThreshold c N = 8*varSupThreshold c N + 3*varSupThreshold c N by ring,
          Real.exp_add]
        ring

/-- The law and all constants in the mean bound are fixed before the particle
number. The modulus constant can depend on the chosen sample. -/
theorem varSup_select (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : Ω → Prop) (hg : ∀ᵐ ω ∂μ, good ω)
    (F : ℕ → ι → ℝ → Ω → ℝ) (E : ℕ → ι → ℝ → Ω → ℝ → ℝ)
    (hT : 0 < T) (hc : 0 < c) (hd : c < d) (hA : 0 < A) (hB : 0 < B)
    (hmean : ∀ᶠ N : ℕ in atTop, ∀ i, ∀ t ∈ Icc (T/2) T,
      (∫⁻ ω, ENNReal.ofReal (F N i t ω) ∂μ) ≤ ENNReal.ofReal (A*Real.exp (-B*varSupThreshold d N)) ∧
      Measurable (F N i t))
    (hmod : ∀ ω, good ω → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ i,
      ∀ t ∈ Icc (T/2) T, ∀ s ∈ Icc (T/2) T,
        |F N i t ω - F N i s ω| ≤ C * Real.sqrt (N * |t-s|))
    (he : ∀ ω, good ω → ∀ N : ℕ, 2 ≤ N → ∀ i, ∀ t ∈ Icc (T/2) T, ∀ u,
      E N i t ω u ≤ Real.exp (u/2) * F N i t ω) :
    ∃ (C : ℝ) (ω : Ω) (N₀ : ℕ), 0 < C ∧ 2 ≤ N₀ ∧ good ω ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ i, (⨆ t : Icc (T/2) T, E N i t.1 ω (varSupThreshold c N)) ≤
        C * Real.exp (-varSupThreshold c N) := by
  classical
  have hex (N : ℕ) : ∃ g : Finset ℝ, 2 ≤ N →
      (∀ s ∈ g, s ∈ Icc (T/2) T) ∧
      (g.card : ℝ) ≤ (T+2)*N*Real.exp (8*varSupThreshold c N) ∧
      ∀ t ∈ Icc (T/2) T, ∃ s ∈ g, (N:ℝ)*|t-s| ≤ Real.exp (-8*varSupThreshold c N) := by
    by_cases h : 2 ≤ N
    · obtain ⟨g,hg'⟩ := varSup_grid T hT N h (varSupThreshold c N) (Real.exp_pos _).le
      exact ⟨g,fun _ => hg'⟩
    · exact ⟨∅,fun hn => (h hn).elim⟩
  choose g hgrid using hex
  let bad (i : ι) (N : ℕ) := {ω | ∃ s ∈ g N, Real.exp (-3*varSupThreshold c N) < F N i s ω}
  have hall : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ∀ i, ω ∉ bad i N := by
    apply varSup_eventually μ bad
    intro i
    filter_upwards [hmean, grid_loss hT hc hd hA hB, eventually_ge_atTop 2] with N hm hl hN
    obtain ⟨hin,hcard,_⟩ := hgrid N hN
    exact (varSup_bad_grid μ _ (F N i) (varSupThreshold c N) _ (by positivity)
      (fun s hs => hm i s (hin s hs))).trans (ENNReal.ofReal_le_ofReal (hl _ hcard))
  obtain ⟨ω,hω,hok⟩ := (hg.and hall).exists
  obtain ⟨C,hC,hmod'⟩ := hmod ω hω
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 hok
  refine ⟨1+C,ω,max 2 N₀,by positivity,le_max_left _ _,hω,?_⟩
  intro N hN i
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hN
  obtain ⟨hin,_,hclose⟩ := hgrid N hn
  exact varSup_interpolate hC (Real.exp_pos _).le N (g N) hin hclose
    (fun t => F N i t ω) (fun t => E N i t ω (varSupThreshold c N))
    (hmod' N hn i) (fun s hs => le_of_not_gt fun h => h₀ N hn' i ⟨s,hs,h⟩)
    (fun t ht => he ω hω N hn i t ht _)

end RieszChaos.ProofsB
