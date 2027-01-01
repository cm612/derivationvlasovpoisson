module

public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# H4 `eq:exp`: identification with the zero-label stopped marginal

At `k = 0`, the exponential weight of the stopped marginal is exactly the integrand
of `trkH4_expLHS`: the factor `N a²` cancels the `N⁻¹` in `R_t`, and the factor
`ε = ±1` enters as `α = ε a²`.  Since the target space `Fin 0 → Phase` is a
singleton, the total mass of `trkH4_hk` at `k = 0` is the `sampleLaw`-lintegral of
the exponential weight, i.e. `trkH4_expLHS`.

Main declaration: `trkH4_expLHS_eq_hk_zero_univ`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- **`eq:exp` left side as the total mass of the `k = 0` stopped marginal.** -/
theorem trkH4_expLHS_eq_hk_zero_univ
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) {n : ℕ}
    (Z : Config n × Noise n → ℝ → Config n)
    (uY : ℝ → Phase → ℝ) (GY : ℝ → Phase → Pos) (mY : ℝ → ℝ)
    (t : ℝ) (y : Pos) (jc : Fin 3) (ε : ℝ) (hN : 1 ≤ N)
    (huY : ∀ z : Phase, uY t z = trkH4_Ja φ (trkH4_a N) y z.1 jc)
    (hInt : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ j : Fin n,
      IntervalIntegrable (fun s : ℝ =>
        inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j)
          (GY s (Z ω s j))) volume 0 t) :
    trkH4_expLHS φ m N b M0 T E fIn W γ Z GY mY t y jc ε =
      trkH4_hk φ m N b M0 T E 0 (Nat.zero_le n) (ε * (trkH4_a N) ^ 2)
        uY GY mY fIn W Z t t Set.univ := by
  classical
  have hNne : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact ne_of_gt this
  let wtExp : (Config n × Noise n) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (trkH4_chi φ m N b M0 T E (Z ω) t *
      Real.exp (ε * (N : ℝ) * (trkH4_a N) ^ 2 *
        trkH4_R φ (trkH4_a N) N E fIn W γ mY GY (Z ω) t y jc))
  let wtHk : (Config n × Noise n) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (trkH4_weight φ m N b M0 T E 0 (Nat.zero_le n)
      (ε * (trkH4_a N) ^ 2) uY GY mY Z t t ω)
  have hwt_ae : wtExp =ᵐ[sampleLaw n fIn W] wtHk := by
    filter_upwards [hInt] with ω hIntω
    dsimp [wtExp, wtHk]
    congr 1
    unfold trkH4_weight trkH4_R
    have hsum : (∑ j : Fin n, if (0 : ℕ) ≤ (j : ℕ) then
        (uY t (Z ω t j) - mY t) else 0) =
        ∑ j : Fin n, (uY t (Z ω t j) - mY t) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hsum]
    have hsumInt : (∑ j : Fin n, ∫ s in (0 : ℝ)..t,
        inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j) (GY s (Z ω s j))) =
        ∫ s in (0 : ℝ)..t, ∑ j : Fin n,
          inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j) (GY s (Z ω s j)) := by
      symm
      exact intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := t)
        (s := Finset.univ)
        (f := fun j : Fin n => fun s : ℝ =>
          inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j) (GY s (Z ω s j)))
        (fun j _ => hIntω j)
    rw [show (∑ j : Fin n,
          (trkH4_Ja φ (trkH4_a N) y (Z ω t j).1 jc - mY t -
            ∫ s in (0 : ℝ)..t,
              inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j) (GY s (Z ω s j)))) =
        (∑ j : Fin n, (trkH4_Ja φ (trkH4_a N) y (Z ω t j).1 jc - mY t)) -
          ∑ j : Fin n, ∫ s in (0 : ℝ)..t,
            inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j) (GY s (Z ω s j)) by
      rw [Finset.sum_sub_distrib]]
    rw [hsumInt]
    have hsumJa : (∑ j : Fin n, (trkH4_Ja φ (trkH4_a N) y (Z ω t j).1 jc - mY t)) =
        ∑ j : Fin n, (uY t (Z ω t j) - mY t) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [huY]
    rw [hsumJa]
    have hNne' : (N : ℝ) ≠ 0 := hNne
    have hcancel : ε * (N : ℝ) * (trkH4_a N) ^ 2 * (N : ℝ)⁻¹ =
        ε * (trkH4_a N) ^ 2 := by
      field_simp
    have harg : ε * (N : ℝ) * (trkH4_a N) ^ 2 *
          ((N : ℝ)⁻¹ * ((∑ j : Fin n, (uY t (Z ω t j) - mY t)) -
            ∫ s in (0 : ℝ)..t, ∑ j : Fin n,
              inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j) (GY s (Z ω s j)))) =
        (ε * (trkH4_a N) ^ 2) * (∑ j : Fin n, (uY t (Z ω t j) - mY t)) -
          (ε * (trkH4_a N) ^ 2) *
            ∫ s in (0 : ℝ)..t, ∑ j : Fin n,
              inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j) (GY s (Z ω s j)) := by
      rw [← hcancel]
      ring
    rw [harg]
  -- evaluate the total mass of `trkH4_hk`
  unfold trkH4_expLHS trkH4_hk
  change (∫⁻ (ω : Config n × Noise n), wtExp ω ∂(sampleLaw n fIn W)) =
    ((Measure.map (fun ω : Config n × Noise n =>
      fun i : Fin 0 => Z ω t (Fin.castLE (Nat.zero_le n) i))
      ((sampleLaw n fIn W).withDensity wtHk)) Set.univ)
  have hint_eq : (∫⁻ ω, wtExp ω ∂(sampleLaw n fIn W)) =
      ∫⁻ ω, wtHk ω ∂(sampleLaw n fIn W) := lintegral_congr_ae hwt_ae
  rw [hint_eq]
  have hconst : (fun ω : Config n × Noise n =>
      fun i : Fin 0 => Z ω t (Fin.castLE (Nat.zero_le n) i)) =
      fun _ => (fun i : Fin 0 => Fin.elim0 i) := by
    funext ω i
    exact Fin.elim0 i
  rw [hconst, Measure.map_const]
  simp [MeasureTheory.withDensity_apply _ MeasurableSet.univ]

end VPFPChaos.Tracking.H4
