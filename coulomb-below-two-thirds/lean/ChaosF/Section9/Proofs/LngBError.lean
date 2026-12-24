module

public import ChaosF.Section9.Proofs.LngBVelocity

/-! # Integrating the velocity error through the first total-impulse stop -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma lngB_far_int (hN : 2 ≤ N) (hf : ChaosData T pad Cf cf f)
    (D : Block N) (hD : Physical D T pad f) (hpad : D.tf < pad) (j : Fin N) :
    IntegrableOn (fun v => ‖charge N • ∑ i ∈ Finset.univ.filter
      (fun i => i ≠ j ∧ sc xb N < D.r v i j), coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1) -
        E f (D.t₀ + v) (D.γ v j).1‖) (Icc 0 D.tf) := by
  have hfield : IntegrableOn (fun v => E f (D.t₀ + v) (D.γ v j).1) (Icc 0 D.tf) volume := (lngB_field_cont D hD hf hpad _ (lngA_phys_gamma D hD j)).integrableOn_Icc
  simp_rw [Finset.sum_filter]
  let F (v : ℝ) (i : Fin N) := coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1)
  have hsum : IntegrableOn (fun v => ∑ i, if i ≠ j ∧ sc xb N < D.r v i j then F v i else 0)
      (Icc 0 D.tf) := by
    refine integrable_finsetSum _ fun i _ => ?_
    by_cases hi : i = j
    · subst i
      simp
    have hc : IntegrableOn (fun v => F v i) (Icc 0 D.tf) volume := (lngB_force_cont D hD hN j i (Ne.symm hi)).integrableOn_Icc
    have hset := (lngA_closed_r D hD i j (sc xb N)).measurableSet.compl
    refine (hc.indicator hset).congr_fun ?_ measurableSet_Icc
    intro v hv
    simp [Set.indicator, hi, hv, F]
  exact ((hsum.smul (charge N)).sub hfield).norm

lemma lngB_near_int (hN : 2 ≤ N) (D : Block N) (hD : Physical D T pad f) (j : Fin N) :
    IntegrableOn (fun v => ∑ i ∈ Finset.univ.filter
      (fun i => i ≠ j ∧ D.r v j i ≤ sc xb N), D.F v j i) (Icc 0 D.tf) := by
  refine omi_filter_cont (fun v i => D.F v j i) (fun v i => i ≠ j ∧ D.r v j i ≤ sc xb N)
    (lngA_phys_F D hD hN j) ?_
  intro i
  by_cases hi : i = j
  · simp [hi]
  · simpa only [ne_eq, hi, not_false_eq_true, true_and] using
      (lngA_closed_r D hD j i (sc xb N)).measurableSet

theorem lngB_error (hN : 2 ≤ N) (hf : ChaosData T pad Cf cf f) (D : Block N)
    (hD : Physical D T pad f) (hpad : D.tf < pad) (H : Entries N) (hh : IsHistory D H)
    (P : Pm) (hforce : ForceTests P D f) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (he : u ≤ entry D H j) {a : ℝ} (ha : 0 ≤ a) (hat : u ≤ att D H a j)
    {A : ℝ} (hA : 0 ≤ A) (hvel : ∀ v ∈ Icc 0 u, ‖(D.γ v j).2 - (D.bar v j).2‖ ≤ A) :
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ a +
      P.Lc N * (u + (N : ℝ) ^ (-10 : ℝ)) * (sc xb N + Real.sqrt (likelihoodScale N * charge N / sc xb N) +
        likelihoodScale N * charge N / sc xb N ^ 2) + u * (Cf * (u * A)) := by
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
    ((lngB_near_int hN D hD j).mono_set hsub)
  have hf' := (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
    ((lngB_far_int hN hf D hD hpad j).mono_set hsub)
  have hb := lngB_tot_le D hD hN H hh hu j ha hat
  rw [tot, min_eq_left he] at hb
  have hs := hforce.signed j 0 ⟨le_rfl, hD.range.1⟩ u hu
  rw [sub_zero] at hs
  obtain ⟨hg, hdiff⟩ := lngB_velocity_integral hN hf D hD hpad j hu
  have hc : IntervalIntegrable (fun _ : ℝ => Cf * (u * A)) volume 0 u := intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on hu.1 hg.norm ((hi.add hf').add hc)
    (fun v hv => (lngB_force_split D v j (E f (D.t₀ + v) (D.γ v j).1)
      (E f (D.t₀ + v) (D.bar v j).1)).trans (add_le_add le_rfl
        ((sp_E_lip T pad Cf cf f hf _ (lngB_shift_mem D hD hpad (hsub hv)) _ _).trans
          (mul_le_mul_of_nonneg_left ((lngB_pos_le D hD hpad (hsub hv) j
            (fun x hx => hvel x ⟨hx.1, hx.2.trans hv.2⟩)).trans
            (mul_le_mul_of_nonneg_right hv.2 hA)) hf.C_pos.le))))
  rw [intervalIntegral.integral_add (hi.add hf') hc, intervalIntegral.integral_add hi hf',
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  exact hdiff.trans (hm.trans (add_le_add (add_le_add hb hs) le_rfl))

end ChaosF.Proofs
