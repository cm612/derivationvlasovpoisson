module

public import ChaosF.Section3.Proofs.CpDefs

/-! Uniform packing of lattice centres near one phase point. -/

@[expose] public section

namespace ChaosF.Proofs

lemma lngC_slow_pack : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ z : Phase,
    ∀ S : Finset cp_Lat, ((S.filter (fun e => ‖z - w • mx_pt e‖ ≤ 10*w)).card : ℝ) ≤ C := by
  classical
  obtain ⟨M, hM, hpack⟩ := mx_pack_gen (l := 1) one_pos
  refine ⟨(M + 1) / Real.exp (-16), by positivity, ?_⟩
  intro w hw z S
  let A := S.filter (fun e => ‖z - w • mx_pt e‖ ≤ 10*w)
  let p : Phase := w⁻¹ • z
  have hstep (e : cp_Lat) (he : e ∈ A) :
      Real.exp (-16) ≤ Real.exp (-(1 * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) := by
    have he' := (Finset.mem_filter.mp he).2
    have hn : ‖p - mx_pt e‖ ≤ 10 := by
      have heq : p - mx_pt e = w⁻¹ • (z - w • mx_pt e) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), inv_mul_eq_div]
      exact (div_le_iff₀ hw).mpr he'
    rw [Prod.norm_def, max_le_iff] at hn
    have hsq₁ := pow_le_pow_left₀ (norm_nonneg (p - mx_pt e).1) hn.1 2
    have hsq₂ := pow_le_pow_left₀ (norm_nonneg (p - mx_pt e).2) hn.2 2
    have hsqrt : √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2) ≤ 16 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    exact Real.exp_le_exp.mpr (by linarith)
  change (A.card : ℝ) ≤ _
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ = ∑ _e ∈ A, Real.exp (-16) := by simp
    _ ≤ _ := (Finset.sum_le_sum (fun e he => hstep e he)).trans ((hpack p A).trans (by linarith))

lemma lngC_slow_pack_sum : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ z : Phase,
    ∀ S : Finset cp_Lat, ∀ f : cp_Lat → ℝ, ∀ B : ℝ, 0 ≤ B →
      (∀ e ∈ S, f e ≤ B) →
      (∀ e ∈ S, 10*w < ‖z - w • mx_pt e‖ → f e = 0) →
      ∑ e ∈ S, f e ≤ C * B := by
  classical
  obtain ⟨C, hC, hpack⟩ := lngC_slow_pack
  refine ⟨C, hC, ?_⟩
  intro w hw z S f B hB hf hzero
  let A := S.filter (fun e => ‖z - w • mx_pt e‖ ≤ 10*w)
  have hs : ∑ e ∈ A, f e = ∑ e ∈ S, f e := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e he => by
      split_ifs with h
      · rfl
      · exact (hzero e he (lt_of_not_ge h)).symm
  rw [← hs]
  calc
    _ ≤ ∑ _e ∈ A, B := Finset.sum_le_sum fun e he => hf e (Finset.mem_filter.mp he).1
    _ = (A.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hpack w hw z S) hB

end ChaosF.Proofs
