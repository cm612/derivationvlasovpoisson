module

public import RieszChaos.ProofsB.VarSup.ProcessMesh
public import RieszChaos.ProofsB.VarSup.ProcessData
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- If the mean cost of each good increment is at most proportional to its
duration, the probability of exceeding a fixed amplitude on the good prefix
is bounded by the total mean cost divided by that amplitude. -/
theorem varSup_process_variation {T : ℝ} (hT : 0 < T) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → Set.Icc (0 : ℝ) T → ℝ)
    (good : Ω → Set.Icc (0 : ℝ) T → Prop)
    (hd : ∀ z t, good z t → ∀ s, s ≤ t → good z s)
    (hc : ∀ᵐ z ∂μ, Continuous (x z) ∧ x z ⟨0, le_rfl, hT.le⟩ = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hi : ∀ s t, s ≤ t → ∃ b : Ω → ℝ, Integrable b μ ∧ (∀ z, 0 ≤ b z) ∧
      (∀ᵐ z ∂μ, good z t → |x z t - x z s| ≤ b z) ∧
        (∫ z, b z ∂μ) ≤ L * dist s t)
    {ε : ℝ} (he : 0 < ε) :
    μ {z | ∃ t, good z t ∧ ε < |x z t|} ≤ ENNReal.ofReal (L * T / ε) := by
  have hmono (n : ℕ) : Monotone (varSupProcessTimeMesh hT n) := by
    intro i j hij
    change min T ((i : ℝ) * T / (n : ℝ)) ≤ min T ((j : ℝ) * T / (n : ℝ))
    gcongr
  choose b hbi hb₀ hba hbe using fun n i =>
    hi (varSupProcessTimeMesh hT n i) (varSupProcessTimeMesh hT n (i + 1)) (hmono n (Nat.le_succ i))
  let C (n : ℕ) (z : Ω) : ℝ := ∑ i ∈ Finset.range n, b n i z
  have hCi (n : ℕ) : Integrable (C n) μ := integrable_finsetSum _ fun i _ => hbi n i
  have hC₀ (n : ℕ) (z : Ω) : 0 ≤ C n z := Finset.sum_nonneg fun i _ => hb₀ n i z
  have hCe (n : ℕ) : (∫ z, C n z ∂μ) ≤ L * T := by
    by_cases hn : 0 < n
    · unfold C
      rw [integral_finsetSum _ fun i _ => hbi n i]
      calc
        _ ≤ ∑ _i ∈ Finset.range n, L * (T / (n : ℝ)) :=
          Finset.sum_le_sum fun i hi => by
            rw [← varSup_mesh_step hT n i hn (Finset.mem_range.mp hi), dist_comm]
            exact hbe n i
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
    · rw [Nat.eq_zero_of_not_pos hn]
      simp only [C, Finset.range_zero, Finset.sum_empty, integral_zero]
      exact mul_nonneg hL hT.le
  let A (n : ℕ) : Set Ω := {z | ε ≤ C n z}
  have hA (n : ℕ) : μ (A n) ≤ ENNReal.ofReal (L * T / ε) := by
    have hmark := meas_ge_le_lintegral_div
      (f := fun z => ENNReal.ofReal (C n z)) ((hCi n).aemeasurable.ennreal_ofReal)
      (ENNReal.ofReal_ne_zero_iff.mpr he) ENNReal.ofReal_ne_top
    rw [← ofReal_integral_eq_lintegral_ofReal (hCi n) (ae_of_all _ (hC₀ n))] at hmark
    rw [ENNReal.ofReal_div_of_pos he]
    exact (measure_mono (fun z hz => ENNReal.ofReal_le_ofReal (show ε ≤ C n z from hz))).trans
      (hmark.trans (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hCe n)) _))
  let B (m : ℕ) : Set Ω := ⋂ n ≥ m, A n
  have hB : Monotone B := fun _ _ hmn _ hz =>
    mem_iInter₂.mpr fun n hn => mem_iInter₂.mp hz n (hmn.trans hn)
  let idx (t : Icc (0 : ℝ) T) (n : ℕ) := ⌊(n : ℝ) * (t : ℝ) / T⌋₊
  have hidx (t : Icc (0 : ℝ) T) (n : ℕ) : idx t n ≤ n :=
    Nat.floor_le_of_le ((div_le_iff₀ hT).mpr
      (mul_le_mul_of_nonneg_left t.property.2 (by positivity)))
  have hleft (t : Icc (0 : ℝ) T) (n : ℕ) (hn : 0 < n) :
      (idx t n : ℝ) * T / (n : ℝ) ≤ (t : ℝ) := by
    have hl : (idx t n : ℝ) ≤ (n : ℝ) * (t : ℝ) / T :=
      Nat.floor_le (by exact div_nonneg (mul_nonneg (by positivity) t.property.1) hT.le)
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      (by rw [mul_comm (t : ℝ)]; exact (le_div_iff₀ hT).mp hl)
  have hmesh (t : Icc (0 : ℝ) T) : Tendsto (fun n => varSupProcessTimeMesh hT n (idx t n)) atTop (𝓝 t) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat T)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : (n : ℝ) * (t : ℝ) / T < (idx t n : ℝ) + 1 := Nat.lt_floor_add_one _
    change dist (min T ((idx t n : ℝ) * T / (n : ℝ))) (t : ℝ) ≤ _
    rw [min_eq_right ((hleft t n hn).trans t.property.2), Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (hleft t n hn))]
    refine (le_div_iff₀ hn').mpr ?_
    rw [neg_sub, sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [(div_lt_iff₀ hT).mp hlt]
  have hsub : {z | ∃ t, good z t ∧ ε < |x z t|} ≤ᵐ[μ] ⋃ m, B m := by
    filter_upwards [hc, ae_all_iff.2 fun n => ae_all_iff.2 (hba n)] with z hzc hba'
    rintro ⟨t, ht, hinc⟩
    have hlarge := (hzc.1.continuousAt.tendsto.comp (hmesh t)).abs.eventually_const_lt hinc
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hlarge.and (eventually_ge_atTop (1 : ℕ)))
    refine mem_iUnion.mpr ⟨m, mem_iInter₂.mpr fun n hn => ?_⟩
    have hn' := (hm n hn).2
    have hgood (i : ℕ) (hi : i ∈ Finset.range (idx t n)) :
        good z (varSupProcessTimeMesh hT n (i + 1)) := by
      refine hd z t ht _ ((hmono n (Finset.mem_range.mp hi)).trans ?_)
      exact (min_le_right _ _).trans (hleft t n hn')
    have hzero : x z (varSupProcessTimeMesh hT n 0) = 0 := by
      rw [show varSupProcessTimeMesh hT n 0 = ⟨0, le_rfl, hT.le⟩ by
        apply Subtype.ext
        simp [varSupProcessTimeMesh, hT.le]]
      exact hzc.2
    change ε ≤ C n z
    calc
      ε ≤ |x z (varSupProcessTimeMesh hT n (idx t n))| := (hm n hn).1.le
      _ = |∑ i ∈ Finset.range (idx t n),
          (x z (varSupProcessTimeMesh hT n (i + 1)) - x z (varSupProcessTimeMesh hT n i))| := by
        rw [Finset.sum_range_sub (fun i => x z (varSupProcessTimeMesh hT n i)), hzero, sub_zero]
      _ ≤ ∑ i ∈ Finset.range (idx t n),
          |x z (varSupProcessTimeMesh hT n (i + 1)) - x z (varSupProcessTimeMesh hT n i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (idx t n), b n i z :=
        Finset.sum_le_sum fun i hi => hba' n i (hgood i hi)
      _ ≤ C n z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hidx t n))
        (fun i _ _ => hb₀ n i z)
  refine (measure_mono_ae hsub).trans ?_
  rw [hB.measure_iUnion]
  exact iSup_le fun m => (measure_mono (fun _ hz => mem_iInter₂.mp hz m le_rfl)).trans (hA m)

end RieszChaos.ProofsB
