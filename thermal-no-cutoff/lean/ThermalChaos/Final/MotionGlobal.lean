module

public import ThermalChaos.Final.Claims

/-! # Almost-sure global existence for the moving initial law (repulsion, TeX `rem:motion`)

The translated configuration `shiftConfig (b, u) Z` keeps distinct lifted positions when `Z` does: the position
differences change by a lattice vector (zero in the trap). Repulsion then gives global existence on the set of distinct
configurations, whose complement is `initialLaw`-null, and `movingInitial` is the image of `initialLaw` under the
measurable equivalence `motionConfigEquiv`. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- Translation by `(b, u)` (with wrapping) preserves distinctness of the lifted configuration. -/
theorem ext_distinct_shift (g : Geometry) {N : ℕ} (b u : Pos) (Z : Config g N)
    (h : distinct g (fun i => lift g (Z i))) : distinct g (fun i => lift g (shiftConfig g b u Z i)) := by
  intro i j hij
  have hn := h i j hij
  cases g with
  | trap w =>
    have e : (lift (Geometry.trap w) (shiftConfig (Geometry.trap w) b u Z i)).1 -
        (lift (Geometry.trap w) (shiftConfig (Geometry.trap w) b u Z j)).1 =
          (lift (Geometry.trap w) (Z i)).1 - (lift (Geometry.trap w) (Z j)).1 := by
      simp only [lift, shiftConfig, shiftPhase, wrap]
      abel
    show _ - _ ∉ singularSet (Geometry.trap w)
    rw [e]
    exact hn
  | torus =>
    have hA : (lift Geometry.torus (shiftConfig Geometry.torus b u Z i)).1 -
        (lift Geometry.torus (shiftConfig Geometry.torus b u Z j)).1 =
        wrapVec ((Z i).1.val + b) - wrapVec ((Z j).1.val + b) := rfl
    rw [hA]
    intro hmem
    apply hn
    have h1 : ((Z i).1.val + b) - wrapVec ((Z i).1.val + b) ∈ latticeSub :=
      (GreenProofs.ga_wrap _).2.1
    have h2 : ((Z j).1.val + b) - wrapVec ((Z j).1.val + b) ∈ latticeSub :=
      (GreenProofs.ga_wrap _).2.1
    have hmem' : wrapVec ((Z i).1.val + b) - wrapVec ((Z j).1.val + b) ∈ latticeSub := hmem
    have heq : (lift Geometry.torus (Z i)).1 - (lift Geometry.torus (Z j)).1 =
        (wrapVec ((Z i).1.val + b) - wrapVec ((Z j).1.val + b)) +
          ((((Z i).1.val + b) - wrapVec ((Z i).1.val + b)) -
            (((Z j).1.val + b) - wrapVec ((Z j).1.val + b))) := by
      simp only [lift]
      abel
    show (lift Geometry.torus (Z i)).1 - (lift Geometry.torus (Z j)).1 ∈ latticeSub
    rw [heq]
    exact latticeSub.add_mem hmem' (latticeSub.sub_mem h1 h2)

/-- **Global existence for the moving profiles (repulsion).** For an equilibrium `ρ` and `N ≥ 2`, every profile
`(a, a')`: almost surely under `movingInitial`, the repulsive lifetime of the configuration is infinite. -/
theorem moving_global (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g Sign.repel β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (a a' : ℝ → Pos) :
    ∀ᵐ Z ∂(movingInitial g β ρ N a a'), lifetime g Sign.repel Z = ⊤ := by
  rw [ae_iff]
  have hnull := (laws_probability g hg Sign.repel β Cρ hβ hCρ ρ heq N hN).2.2.2.1
  change (initialLaw g β ρ N).map (PathsProofs.motionConfigEquiv g N (a 0) (a' 0))
    {Z | ¬ lifetime g Sign.repel Z = ⊤} = 0
  rw [(PathsProofs.motionConfigEquiv g N (a 0) (a' 0)).map_apply]
  refine measure_mono_null ?_ hnull
  intro Z hZ
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hZ ⊢
  intro hd
  apply hZ
  exact repel_global g hg N hN _ (ext_distinct_shift g (a 0) (a' 0) Z hd)

end ThermalChaos
