module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.MixJetLog

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter
open scoped ContDiff Topology

/-- A fixed-order normalized density jet with arbitrarily small power
growth gives the same property for the logarithmic jet. -/
theorem cut_mix_log_growth_from_density (D : CutTrial) (m : ℕ) (hm : 1 ≤ m)
    (hjet : ∀ ε > (0:ℝ), ∃ A : ℝ, 1 ≤ A ∧ ∀ N ≥ 2,
      ∀ t ∈ profileTimeInterval D.T, ContDiff ℝ (m : ℕ∞ω) (D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧ ∀ i, 1 ≤ i → i ≤ m → ∀ z,
        ‖iteratedFDeriv ℝ i (D.F N t) z‖ ≤ (A*(N:ℝ)^ε) * D.F N t z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ (m : ℕ∞ω) (Real.log ∘ D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧
      ∀ i, 1 ≤ i → i ≤ m → ∀ z,
        ‖iteratedFDeriv ℝ i (Real.log ∘ D.F N t) z‖ ≤ C*(N:ℝ)^ε := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let β := ε/(m:ℝ)
  have hβ : 0 < β := div_pos hε hmR
  obtain ⟨A,hA,H⟩ := hjet β hβ
  have h (j : ℕ) := cut_mix_log_jet_bound (E := Phase) (j+1) (by omega)
  choose C hC hCb using h
  let B := (∑ j ∈ Finset.range m, C j)*A^m
  have hB : 0 ≤ B := mul_nonneg (Finset.sum_nonneg (fun j _ => hC j))
    (pow_nonneg (by linarith) _)
  refine ⟨B,hB,?_⟩
  intro N hN t ht
  obtain ⟨hf,hpos,hder⟩ := H N hN t ht
  have hn₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hp : 1 ≤ (N:ℝ)^β := Real.one_le_rpow hn₁ hβ.le
  have hAp : 1 ≤ A*(N:ℝ)^β := by nlinarith
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z =>
    ((Real.contDiffAt_log).mpr (hpos z).ne').comp z hf.contDiffAt),hpos,?_⟩
  intro i hi him z
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hj : C j ≤ ∑ k ∈ Finset.range m, C k :=
    Finset.single_le_sum (f := C) (fun k _ => hC k) (Finset.mem_range.mpr (by omega))
  have hi' : ContDiff ℝ ((j+1:ℕ) : ℕ∞ω) (D.F N t) :=
    hf.of_le (by exact_mod_cast him)
  calc
    _ ≤ C j * (A*(N:ℝ)^β)^(j+1) :=
      hCb j _ hi' hpos _ hAp (fun i hi hi' => hder i hi (hi'.trans him)) z
    _ ≤ (∑ k ∈ Finset.range m, C k) * (A*(N:ℝ)^β)^m :=
      mul_le_mul hj (pow_le_pow_right₀ hAp him) (by positivity)
        (Finset.sum_nonneg (fun k _ => hC k))
    _ = B*(N:ℝ)^ε := by
      rw [mul_pow, show ((N:ℝ)^β)^m = (N:ℝ)^(β*(m:ℝ)) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn]]
      have hβm : β*(m:ℝ) = ε := by dsimp [β]; field_simp [hmR.ne']
      rw [hβm]
      unfold B
      ring

/-- A shift bounded by a negative power of the particle number changes the
density by a factor at most two, uniformly in position and time. -/
theorem cut_mix_small_translation_from_growth (D : CutTrial)
    (hjet : ∀ ε > (0:ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ N ≥ 2,
      ∀ t ∈ profileTimeInterval D.T, Differentiable ℝ (Real.log ∘ D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧ ∀ z,
        ‖iteratedFDeriv ℝ 1 (Real.log ∘ D.F N t) z‖ ≤ A*(N:ℝ)^ε)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖w‖ ≤ R*(N:ℝ)^(-δ) → D.F N t (z+w) ≤ 2*D.F N t z := by
  obtain ⟨A,hA,H⟩ := hjet (δ/2) (by positivity)
  have hlim : Tendsto (fun N : ℕ => (A*R)*(N:ℝ)^(-(δ/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (show 0 < δ/2 by positivity)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),hlim.eventually (Iic_mem_nhds hl2)] with N hN hsml
  intro t ht z w hw
  obtain ⟨hd,hpos,hJ⟩ := H N hN t ht
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : (A*(N:ℝ)^(δ/2))*‖w‖ ≤ Real.log 2 := calc
    _ ≤ (A*(N:ℝ)^(δ/2)) * (R*(N:ℝ)^(-δ)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (A*R)*(N:ℝ)^(-(δ/2)) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hn, show δ/2 + -δ = -(δ/2) by ring]
    _ ≤ _ := hsml
  exact (cut_mix_log_translation (f := D.F N t) hd hpos hJ z w).trans
    (mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (by norm_num))) (hpos z).le)

end RieszChaos.ProofsB
