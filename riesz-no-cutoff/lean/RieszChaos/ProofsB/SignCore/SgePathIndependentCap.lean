module
public import RieszChaos.ProofsB.SignCore.SgePathIndependentTime
public import RieszChaos.ProofsB.SignCore.SgePathTimeCompose

@[expose] public section
open Set Finset
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The independent time-jet cap transported to the full mark space. This
global cap justifies differentiation under the integrals at fixed N. -/
theorem sge_path_independent_cap {N J : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {row : ScalesRow}
    (hreg : CharacteristicHigherRegularity α T f Φ J)
    (htime : let S := profileTimeInterval T ×ˢ profileTimeInterval T
      ∀ k ≤ J, Continuous (fun p : S × Phase =>
        iteratedFDeriv ℝ k (Φ p.1.1.1 p.1.1.2) p.2))
    (p : Fin N) {s : ℝ} (hs : s ∈ Icc 0 T) (hh : signH row N ≤ 1)
    (I : ScaledPathDerivInput (signBPrime row N) (signH row N) (signBPrime row N)
      (fun r z => independentPath Φ s r z) J) (hN : 1 ≤ N) :
    ∃ R : ℝ, 1 ≤ R ∧ SgePathTimeReg
      (fun x r => sgePathCoordinates row (fun u Z => independentPath Φ s u (Z p)) r x)
      J (signH row N) R := by
  let π : Config N →L[ℝ] Phase := ContinuousLinearMap.proj p
  have hπ : ‖π‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact norm_le_pi_norm x p
  let R := 1 + ∑ k ∈ range (J+1), I.D k
  have hR : 1 ≤ R := le_add_of_nonneg_right (sum_nonneg fun k _ => I.D_nonneg k)
  have hb := (signBPrime_pos' row hN).ne'
  refine ⟨R, hR, ⟨?_, fun k hk x => sge_path_independent_time hreg htime p hs hh k hk x, ?_⟩⟩
  · intro r hr
    exact (I.contDiff r hr).comp π.contDiff
  · intro k hk₀ hk r hr x
    let G := scaledPath (signBPrime row N) (signH row N) (fun r z => independentPath Φ s r z) r
    change ‖iteratedFDeriv ℝ k (G ∘ π) x‖ ≤ _
    rw [π.iteratedFDeriv_comp_right (I.contDiff r hr) x (by exact_mod_cast hk)]
    have hprod : (∏ _ : Fin k, ‖π‖) ≤ 1 := by
      rw [prod_const, card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hπ
    have hD : ‖iteratedFDeriv ℝ k G (π x)‖ ≤ I.D k := by
      simpa [G, hb] using I.deriv r hr k hk₀ hk (π x)
    have hDR : I.D k ≤ R :=
      (single_le_sum (fun j _ => I.D_nonneg j) (mem_range.mpr (by omega))).trans
        (le_add_of_nonneg_left zero_le_one)
    have hpow : R ≤ R^k := by simpa only [pow_one] using pow_le_pow_right₀ hR hk₀
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hprod).trans (hD.trans (hDR.trans hpow)))

#print axioms sge_path_independent_cap

end RieszChaos.ProofsB
