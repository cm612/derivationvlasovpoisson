module
public import RepulsiveChaos.Long.Affine.Kappa
public import RepulsiveChaos.Long.Affine.Cost
public import RepulsiveChaos.Long.Affine.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- G9: common-law integrability and weighted group costs at one scale.
G8 gives overlap and velocity comparability; F7 gives the marked budget. -/
theorem group_cost_sum (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    ∀ tests : FrameTests d, (∀ b ∈ tests.frames, ConvexLip (tests.test b)) →
      (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
    ∀ j : ℤ,
      (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale=j), ∑ b ∈ tests.frames,
        groupChi p a H s fam K b*groupCost p a P H s fam K b (tests.test b)) ≤
        C*logScale p.N*stressJReal p a s := by
  obtain ⟨Ck, hCk, Nk, hk⟩ := group_kappa_sum D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ci, hCi, Ni, hi⟩ := group_cost_integral D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cm, hCm, Nm, hm⟩ := marked_metric_bound D hD
  obtain ⟨Cs, hCs, Ns, hsa⟩ := stress_action_bound D Delta sigma B hDelta hD hσ (by linarith) hB
  refine ⟨Ck + Ci * Cm, by positivity, max (max (max Nk Ni) Nm) Ns, ?_⟩
  intro n d p a hfix hN hsd full hfv P H s rho hd hH hs hrho hNTB fam hfam tests hconv hnorm j
  have hNk : Nk ≤ p.N := le_trans (le_max_left Nk Ni)
    (le_trans (le_max_left _ Nm) (le_trans (le_max_left _ Ns) hN))
  have hNi : Ni ≤ p.N := le_trans (le_max_right Nk Ni)
    (le_trans (le_max_left _ Nm) (le_trans (le_max_left _ Ns) hN))
  have hNm : Nm ≤ p.N := le_trans (le_max_right _ Nm) (le_trans (le_max_left _ Ns) hN)
  have hNs : Ns ≤ p.N := le_trans (le_max_right _ Ns) hN
  have hLD : LongData p a full H s rho := by
    unfold LongData; exact ⟨hsd, hfv, hH, hs, hrho, hNTB⟩
  obtain ⟨-, hJ, hkR⟩ := hsa p a hfix hNs hsd s hs
  have hMb := (hm p a hfix.1 hNm hsd P H s hd hH hs hJ tests hconv hnorm).2
  have hKb := hk p a hfix hNk full H s rho hLD fam hfam tests.frames j
  have hIb := hi p a hfix hNi full P H s rho hd hLD fam hfam tests hconv j
  have hsplit : (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b))
      = (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
          groupChi p a H s fam K b * (((groupLabels p a H s fam K).card : ℝ) *
            (metricKappa p / heightUnit K.scale)))
        + (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
          groupChi p a H s fam K b * ∑ i ∈ groupLabels p a H s fam K,
            ∫ t in groupInterior p a H s fam K, (metricKinetic p a P H t b (tests.test b) i +
              ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold groupCost groupLabelCost
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
  have hS0 : (0:ℝ) ≤ stressJReal p a s := le_trans (Nat.cast_nonneg _) hkR
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of hsd.valid.1
  have hkS : Ck * (p.k:ℝ) ≤ Ck * (logScale p.N * stressJReal p a s) := by
    have h1 : (p.k:ℝ) ≤ logScale p.N * stressJReal p a s := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 hCk.le
  have hIS : Ci * (∫ τ in Icc 0 (H * s), ∑ b ∈ tests.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (tests.test b) i +
          ∑ l, markedWeight p a H τ i l * metricChord p a P H τ b (tests.test b) i l))
      ≤ Ci * (Cm * logScale p.N * stressJReal p a s) := mul_le_mul_of_nonneg_left hMb hCi.le
  rw [hsplit]
  have hcomb : (Ck + Ci * Cm) * logScale p.N * stressJReal p a s
      = Ck * (logScale p.N * stressJReal p a s) + Ci * (Cm * logScale p.N * stressJReal p a s) := by
    ring
  rw [hcomb]
  linarith

end RepulsiveChaos
