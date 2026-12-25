module

public import ChaosF.Section9.Proofs.LngABatch

/-! # Weighted union bound for disjoint batches of tuples -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

theorem lngA_bsum {ι : Type} [Fintype ι] {N M : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (X : Fin M → Finset (Fin N)) (W : ι → Fin M → Set (Config N))
    (q : ι → ℝ) (b : ι → ℕ) (T₀ : ℝ)
    (hq : ∀ σ, 0 ≤ q σ)
    (hprob : ∀ F : Finset (VcBatch ι M), lngA_bdis X F → (∀ x ∈ F, x.2.card = b x.1) →
      Measure.pi (fun _ : Fin N => μ) (lngA_bev W F) ≤ ENNReal.ofReal (∏ x ∈ F, q x.1 ^ b x.1))
    (hb1 : ∀ σ, 1 ≤ b σ) (hbq : ∀ σ, Real.exp 2 * ((M : ℝ) * q σ) ≤ b σ)
    (hsum : ∑ σ, Real.exp (-(b σ : ℝ) / 2) ≤ 1) :
    ∃ G : Set (Config N), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (1 - T₀ / 2)) ∧
      ∀ Z ∈ G, ∀ F ⊆ vc_X M b, lngA_bdis X F → Z ∈ lngA_bev W F → (vc_tot b F : ℝ) < T₀ := by
  let ν := Measure.pi (fun _ : Fin N => μ)
  let Ff := (vc_X M b).powerset.filter fun F => lngA_bdis X F ∧ T₀ ≤ (vc_tot b F : ℝ)
  let P := lngA_bev W
  let B : Set (Config N) := ⋃ F ∈ Ff, P F
  refine ⟨(toMeasurable ν B)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl,measure_toMeasurable]
    calc (Measure.pi fun _ : Fin N => μ) B ≤ ∑ F ∈ Ff, (Measure.pi fun _ : Fin N => μ) (P F) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ F ∈ Ff, ENNReal.ofReal (Real.exp (-T₀ / 2) * vc_pf q b F) := by
          refine Finset.sum_le_sum fun F hF => ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hF
          obtain ⟨hFX, hadm, hT⟩ := hF
          have hcard : ∀ x ∈ F, x.2.card = b x.1 := fun x hx =>
            (vc_mem_X b x).1 (hFX hx)
          refine (hprob F hadm hcard).trans (ENNReal.ofReal_le_ofReal ?_)
          exact vc_pf_ge q b T₀ F hT hq
      _ = ENNReal.ofReal (∑ F ∈ Ff, Real.exp (-T₀ / 2) * vc_pf q b F) :=
          (ENNReal.ofReal_sum_of_nonneg fun F _ =>
            mul_nonneg (Real.exp_pos _).le (vc_pf_nonneg q b hq F)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-T₀ / 2) * Real.exp 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun F _ _ => vc_pf_nonneg q b hq F)).trans
              (vc_pf_sum_le q b hq hb1 hbq hsum)) (Real.exp_pos _).le
      _ = ENNReal.ofReal (Real.exp (1 - T₀ / 2)) := by
          rw [← Real.exp_add]; congr 2; ring
  · intro Z hZ F hF hd hz
    by_contra! hge
    apply hZ
    exact subset_toMeasurable ν B (Set.mem_iUnion₂.mpr
      ⟨F,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF,hd,hge⟩,hz⟩)

end ChaosF.Proofs
