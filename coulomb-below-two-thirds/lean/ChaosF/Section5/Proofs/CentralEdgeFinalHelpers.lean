module
public import ChaosF.Section5.Proofs.CentralDiagTest
public import ChaosF.Section5.Proofs.BallVisits
public import ChaosF.Section5.Proofs.CentralEdgeMask

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

theorem central_sample_inter {N : ℕ} {μ : Measure (Config N)} {a a' : ℝ}
    (ha : a+1≤a') (hp : 1≤likelihoodScale N) {G H : Set (Config N)}
    (hG : SampleGood a' 1 μ G) (hH : SampleGood a' 1 μ H) : SampleGood a 1 μ (G∩H) := by
  refine ⟨hG.1.inter hH.1,?_⟩
  rw [compl_inter,one_mul]
  exact (measure_union_le _ _).trans ((by simpa only [one_mul] using add_le_add hG.2 hH.2 : μ Gᶜ+μ Hᶜ≤_).trans (confidence_two ha hp))

theorem central_sample_of_test {N : ℕ} {μ : Measure (Config N)} {a : ℝ} {G : Set (Config N)}
    {n : ℕ} (hn : a*likelihoodScale N≤(n:ℝ)) (hm : MeasurableSet G)
    (hp : μ Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ)))) : SampleGood a 1 μ G :=
  ⟨hm,by rw [one_mul]; exact hp.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hn])))⟩

/-- The squared edge is at most the linear capped coefficient. -/
theorem central_edge_diag_le {N : ℕ} {a : Fin N→Fin N→Phase} {ell tc V : ℝ} {i j : Fin N}
    (hell : 0<ell) (hV : ‖a i j‖≤V) :
    ballVisitEdge a ell tc i j≤min 1 (V/ell) := by
  have hV0 : 0≤V := (norm_nonneg _).trans hV
  unfold ballVisitEdge
  split
  · unfold edgeD
    refine (le_min (min_le_left _ _) ?_)
    by_cases hv : 1≤V/ell
    · exact (min_le_left _ _).trans hv
    · refine (min_le_right _ _).trans ?_
      have hnorm : ‖a i j‖/ell≤V/ell := div_le_div_of_nonneg_right hV hell.le
      rw [←div_pow]
      exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hell.le) hnorm 2).trans
        (by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hv) (show 0≤V/ell by positivity)])
  · exact le_min zero_le_one (by positivity)

end ChaosF.Proofs
