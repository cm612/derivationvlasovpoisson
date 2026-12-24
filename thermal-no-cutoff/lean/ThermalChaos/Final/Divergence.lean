module
public import ThermalChaos.Final.Gibbs.Region
public import ThermalChaos.Paths.Motion

/-! Gate E2b, block T.  T10: no finite Gibbs measure for attraction (TeX L122-124, L264-284). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- T10a (TeX L264-269, "one pair already gives `∫_0^a r² e^{βq/r} dr = ∞`"): for attraction and every
`N ≥ 2`, `β > 0`, in either geometry, the would-be Gibbs weight `e^{-βℋ}` of the `N`-particle system is
not integrable over phase space: `∫ e^{-βℋ} = ∞` (`ℝ≥0∞` integral against `configMeasure`).
Proof route: restrict to a positive-measure region where the other positions are separated from the
pair and from each other, all velocities and (in the trap) positions are in a compact set, so that all
other factors are bounded below (`green_bounds`: `green ≥ -C`); the pair integral is
`∫_{|x| ≤ a} r² e^{β q /r + O(1)} dr = ∞` (substitute `u = 1/r`; the periodic correction to `1/r` is bounded
near the origin, `TorusGreenSpec.singular`).  This is why only a stopped sublaw (A4) and no attractive
Gibbs measure is used, and no almost-sure global existence for fixed `N` is claimed anywhere. -/
theorem attractive_gibbs_diverges (g : Geometry) (hg : ValidGeometry g) (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 2 ≤ N) :
    ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * hamiltonian g .attract Z)) ∂configMeasure g N = ⊤ :=
  FinalProofs.attractive_gibbs_diverges_proof g hg β hβ N hN

end ThermalChaos
