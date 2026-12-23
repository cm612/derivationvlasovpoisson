module

public import VPFPChaos.Stops.FirstGen
public import VPFPChaos.Stops.FirstHit
public import VPFPChaos.Stops.OriginalPair

/-! # The flux term of the first approach (`flux_term` of `FirstApproachPlan.lean`)

Fubini for the density of the marked triple turns the term of the third particle into the pairing of the
flux `J_i` with the velocity gradients of the test function (`Jreg_pairing_C3b`). The flux vanishes off the good
set `𝒜_2` and, almost everywhere, for relative velocities `≥ 2M√L` (`mu_speed` for three particles); where it does
not vanish the gradient is at most the majorant (`grad_pointwise`). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- The flux term: `((N-2)/N) ∫ Σ_i ⟨K(x_i - x_3), ∇_{v_i}ψ⟩ dμ^{(3)}` is at most the integral of `|J_i|` against the gradient majorant. -/
theorem flux_term (D : ExitData I) (hε : I.ε = -1) (h3 : 3 ≤ D.N) {C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I D.N D.M D.l0 C Φ) {t : ℝ≥0} (ht : t ≤ D.T) :
    ENNReal.ofReal ((((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
        inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
          (gradient (fun v => psiPair I D.N D.M Φ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
            ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2) ∂(D.mu h3 t)) ≤
      ∑ i : Fin 2, ∫⁻ w in Aset I.ε I.geom D.N D.A 2, ‖Jflux I D.N 2 i (D.mu h3 t) w‖ₑ * perSum I.geom (gradMaj D.N D.M Φ) (relOf w) := by
  have : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  have : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb D.fIn D.hf.2.2.2.2.1
  obtain ⟨K, hψ⟩ := psiPair_C3b (I := I) h3 D.hM h
  have hΛ : 0 ≤ D.Λ := le_trans (D.hf.2.1 0) (D.hf.2.2.1 0)
  have hμN := pi_initial_le D.N D.fIn D.hf.1 D.hf.2.2.1 hΛ
  obtain ⟨g, hgm, hg0, ⟨Cg,𝒦,h𝒦,hgb⟩, hgood, hden⟩ :=
    exists_joint_density I D.N D.A0 D.A D.M D.Cs D.hCs D.hK D.hW D.hZ hμN rfl h3 D.T
  let g' := g (t : ℝ)
  have hgm' : Measurable g' := hgm.comp (measurable_const.prodMk measurable_id)
  have hg' : Integrable g' := integrable_of_bdd_supp h𝒦.isClosed.measurableSet h𝒦.measure_lt_top.ne
    hgm'.aestronglyMeasurable (fun z => by rw [Real.norm_of_nonneg (hg0 _ _)]; exact (hgb _ _).1)
    (fun z hz => (hgb _ _).2 hz)
  have hfin := isFiniteMeasure_withDensity_ofReal hg'.2
  have hden' : D.mu h3 t = volume.withDensity (fun z => ENNReal.ofReal (g' z)) := hden t ht
  have hsp := mu_speed D h3 ht (0 : Fin 3) 1
  rw [hden'] at hsp ⊢
  have hp := Jreg_pairing_C3b I D.A (by omega : 2 ≤ D.N) 2 h𝒦 hgm' (hg0 _) (hgb _) (hgood _) hψ
  norm_num only [Nat.cast_ofNat] at hp
  refine (ENNReal.ofReal_le_ofReal hp.le).trans ?_
  -- the flux vanishes for large relative velocities
  have hgE : Measurable fun z => ENNReal.ofReal (g' z) := ENNReal.measurable_ofReal.comp hgm'
  rw [ae_withDensity_iff hgE] at hsp
  have hspz := ae_snoc_ae 2 hsp
  have hJspeed : ∀ i : Fin 2, ∀ᵐ z : Fin 2 → Phase, Jreg I D.N 2 i g' z ≠ 0 →
      ‖(z 0).2 - (z 1).2‖ < 2 * D.M * Real.sqrt (Lg D.N) := by
    intro i
    filter_upwards [hspz] with z hz hJ
    by_contra hc
    apply hJ
    unfold Jreg
    rw [integral_eq_zero_of_ae, smul_zero]
    filter_upwards [hz] with yu hyu
    have h0 : g' (Fin.snoc (α := fun _ => Phase) z yu) = 0 := by
      by_contra hne
      have := hyu (by
        rw [ENNReal.ofReal_ne_zero_iff]
        exact lt_of_le_of_ne (hg0 _ _) (Ne.symm hne))
      exact hc this
    simp [h0]
  have hJgood : ∀ i : Fin 2, ∀ z ∉ Aset I.ε I.geom D.N D.A 2, Jreg I D.N 2 i g' z = 0 := by
    intro i z hz
    have hgs : ∀ y : Phase, g' (Fin.snoc (α := fun _ => Phase) z y) = 0 :=
      fun y => hgood _ _ (fun hh => hz (goodConf_snoc_prefix I D.N D.A z y hh))
    simp [Jreg,hgs]
  have hS : MeasurableSet (Aset I.ε I.geom D.N D.A 2) := measurableSet_Aset _ _ _ _ _
  suffices key : ∀ i : Fin 2, ENNReal.ofReal (∫ z, inner ℝ (Jreg I D.N 2 i g' z)
      (gradient (fun v => psiPair I D.N D.M Φ (Function.update z i ((z i).1, v))) (z i).2)) ≤
      ∫⁻ w in Aset I.ε I.geom D.N D.A 2, ‖Jflux I D.N 2 i (volume.withDensity fun z => ENNReal.ofReal (g' z)) w‖ₑ *
        perSum I.geom (gradMaj D.N D.M Φ) (relOf w) by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    exact ENNReal.ofReal_add_le.trans (add_le_add (key 0) (key 1))
  intro i
  have hJae := Jreg_ae_eq I D.N 2 i hgm' (hg0 _) hfin
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_indicator hS]
  refine lintegral_mono_ae ?_
  filter_upwards [hJae, hJspeed i] with z hz hzs
  by_cases hJ : Jreg I D.N 2 i g' z = 0
  · rw [hJ, inner_zero_left, eNorm_zero]; exact zero_le
  have hzA : z ∈ Aset I.ε I.geom D.N D.A 2 := by
    by_contra hc; exact hJ (hJgood i z hc)
  rw [indicator_of_mem hzA, hz]
  have hr : rStar D.N < rd I.geom (z 0).1 (z 1).1 := by
    have := hzA.1 0 1 (by decide)
    rwa [rStarE, ite_eq_right (by rw [hε]; norm_num)] at this
  have hv : ‖(z 0).2 - (z 1).2‖ < velU D.N D.M := (hzs hJ).trans (by unfold velU; linarith)
  have hg1 := grad_pointwise (I := I) h3 D.hM h z hr hv i
  have hN : ∀ {F : Type} [NormedAddCommGroup F] (x : F), ‖x‖ₑ = ENNReal.ofReal ‖x‖ := fun x => (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)).symm
  calc ‖inner ℝ (Jreg I D.N 2 i g' z) (gradient (fun v => psiPair I D.N D.M Φ (Function.update z i ((z i).1, v))) (z i).2)‖ₑ
      ≤ ‖Jreg I D.N 2 i g' z‖ₑ * ‖gradient (fun v => psiPair I D.N D.M Φ (Function.update z i ((z i).1, v))) (z i).2‖ₑ := by
        rw [hN, hN, hN, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [hN]
        exact hg1

end VPFPChaos.Stops
