module

public import ChaosF.Section9.Proofs.OmiRegularSmall

/-! # Integrability of distance-filtered regular pair sums -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set MeasureTheory

lemma omi_regular_F_cont {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (i j : Fin N) :
    Continuous (fun u => charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖) :=
  continuous_const.mul (omi_regular_small_kernel_cont hN E hζ Z hZ i j).norm

lemma omi_regular_Fω_cont {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (i j : Fin N) :
    Continuous (fun u => Fω E (Z u) i j) :=
  omi_regular_small_pair_cont hN E hζ Z hZ i j

theorem omi_regular_meas {N : ℕ} (E : Env) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (a b : ℝ) (S R : Finset (Fin N)) (Q : Fin N → Fin N → Prop) [DecidableRel Q]
    (p : ℝ → ℝ → Prop) [DecidableRel p] (hp : MeasurableSet {r | p r (dm N)})
    (f : ℝ → Fin N → Fin N → ℝ) (hf : ∀ i j, Continuous (fun u => f u i j)) :
    IntervalIntegrable (fun u => ∑ i ∈ S, ∑ j ∈ R.filter
      (fun j => Q i j ∧ p ‖(Z u i).1 - (Z u j).1‖ (dm N)), f u i j) volume a b := by
  have hz : Continuous Z := continuous_iff_continuousAt.mpr fun u => (hZ.2 u).continuousAt
  have hx (i : Fin N) : Continuous (fun u => (Z u i).1) := ((continuous_apply i).comp hz).fst
  rw [intervalIntegrable_iff]
  simp_rw [Finset.sum_filter]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hρ : Continuous (fun u => ‖(Z u i).1 - (Z u j).1‖) := ((hx i).sub (hx j)).norm
  have hr : MeasurableSet {u | p ‖(Z u i).1 - (Z u j).1‖ (dm N)} := hρ.measurable hp
  have hm : MeasurableSet {u | Q i j ∧ p ‖(Z u i).1 - (Z u j).1‖ (dm N)} :=
    (MeasurableSet.const (Q i j)).inter hr
  have hI := intervalIntegrable_iff.mp ((hf i j).intervalIntegrable (μ := volume) a b)
  refine (hI.indicator hm).congr_fun ?_ measurableSet_uIoc
  intro u _
  by_cases h : Q i j ∧ p ‖(Z u i).1 - (Z u j).1‖ (dm N) <;> simp [Set.indicator, h]

end ChaosF.Proofs
