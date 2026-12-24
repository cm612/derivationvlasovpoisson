module
public import RepulsiveChaos.Likelihood.Outer.ExteriorCaps
public import RepulsiveChaos.Likelihood.Outer.ExteriorIntegralTools

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Absolute value of a sum over any subset of the N labels. -/
theorem outer_filtered_abs_sum {N : ℕ} (S : Finset (Fin N)) (u : Fin N → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ S, |u i| ≤ M) :
    |∑ i ∈ S,u i| ≤ (N:ℝ)*M := by
  calc _ ≤ ∑ i ∈ S, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, M := Finset.sum_le_sum h
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast (show S.card ≤ N from (Finset.card_le_univ _).trans_eq (by simp))

theorem outer_triple_cap {N : ℕ} (g D : Fin N → Fin N → Pos)
    {G H : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hg : ∀ i j, ‖g i j‖ ≤ G) (hd : ∀ i j, ‖D i j‖ ≤ H) :
    |∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), inner ℝ (g i j) (D i k)|
        ≤ (N:ℝ)^3*G*H := by
  have h (i j k : Fin N) : |inner ℝ (g i j) (D i k)| ≤ G*H :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hg i j) (hd i k) (norm_nonneg _) hG)
  have h1 (i j : Fin N) : |∑ k ∈ Finset.univ.filter (fun k => k ≠ i), inner ℝ (g i j) (D i k)| ≤
      (N:ℝ)*(G*H) := outer_filtered_abs_sum _ _ (by positivity) (fun k _ => h i j k)
  have h2 (i : Fin N) : |∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), inner ℝ (g i j) (D i k)| ≤
      (N:ℝ)*((N:ℝ)*(G*H)) := outer_filtered_abs_sum _ _ (by positivity) (fun j _ => h1 i j)
  exact (outer_filtered_abs_sum Finset.univ _ (by positivity) (fun i _ => h2 i)).trans_eq (by ring)

/-- Crude polynomial cap of the middle triple correction, using the uniform
logarithmic gradient prefactor supplied by A05. -/
theorem outer_middle_triple_cap {δ σ T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {N : ℕ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    {χ : ℝ → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    {t : ℝ} (ht : t ∈ Icc 0 T) {L : ℝ} (hL : 0 ≤ L) (hLN : L ≤ N)
    (hg : ∀ z z', ‖middleGrad χ δ σ N f φ t z z'‖ ≤
      L*charge N*avgTau δ N/(radiusR δ N)^2) (Z : Config N) :
    |tripleForceError χ δ σ f φ t Z| ≤ (1+2*C)*(N:ℝ)^6 := by
  have hN1 : 1 ≤ N := by omega
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hn : (0:ℝ) < N := zero_lt_one.trans_le hn1
  have hτ1 : avgTau δ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hτ0 : 0 ≤ avgTau δ N := Real.rpow_nonneg hn.le _
  have hq0 : 0 ≤ charge N := inv_nonneg.mpr hn.le
  have hq1 : charge N ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hR : 0 < radiusR δ N := Real.rpow_pos_of_pos hn _
  obtain ⟨hp1,_,_,_,_,hpq,_⟩ := outer_a06_scales δ hδ hδ' hN
  have hb : charge N*avgTau δ N/(radiusR δ N)^2 ≤ 1 := by
    have h0 : 0 ≤ charge N*avgTau δ N := mul_nonneg hq0 hτ0
    have h1 : charge N*avgTau δ N ≤ likelihoodScale δ N*charge N*avgTau δ N := by
      rw [mul_assoc]; exact le_mul_of_one_le_left h0 hp1
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    calc _ ≤ likelihoodScale δ N*charge N*avgTau δ N := h1
      _ ≤ (avgTau δ N)^2*(radiusR δ N)^2 := hpq
      _ ≤ _ := by rw [one_mul]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hG (i j : Fin N) : ‖middleGrad χ δ σ N f φ t (Z i) (Z j)‖ ≤ (N:ℝ) := by
    refine (hg _ _).trans ?_
    calc _ = L*(charge N*avgTau δ N/(radiusR δ N)^2) := by ring
      _ ≤ L := mul_le_of_le_one_right hL hb
      _ ≤ _ := hLN
  have hM : coreM δ N ≤ (N:ℝ)^2 := by
    unfold coreM charge coreRadius
    rw [← Real.rpow_neg_one,← Real.rpow_natCast,← Real.rpow_mul hn.le,← Real.rpow_sub hn,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  have hC0 := hf.C_pos.le
  have hH (i j : Fin N) : ‖forceRow δ σ f t Z i j‖ ≤ (1+2*C)*(N:ℝ)^2 := by
    refine (outer_forceRow_le_envelope hf (stop_padded hf ht) hN δ σ Z i j).trans ?_
    exact ((outer_forceEnvelope_caps δ σ C hN1 hδ hδ' hσ hσ' hC0).2.1 (Z i) (Z j)).2.trans
      (mul_le_mul_of_nonneg_left hM (by positivity))
  unfold tripleForceError
  exact (outer_triple_cap _ _ hn.le (by positivity) hG hH).trans_eq (by ring)

/-- Any fixed polynomial cap times the exponentially small exceptional
length is eventually below any prescribed inverse power. -/
theorem outer_exp_absorbs (δ : ℝ) (hδ' : δ ≤ 1/100) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N:ℝ)^K * Real.exp (-likelihoodScale δ N) ≤ (N:ℝ)⁻¹ := by
  obtain ⟨N₀,hN₀⟩ := stop_grid_absorb δ hδ' (K+1)
  refine ⟨max N₀ 1,fun N hN => ?_⟩
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [← one_div]
  apply (le_div_iff₀ hn).mpr
  have hh := hN₀ N (le_trans (le_max_left _ _) hN)
  rw [pow_succ] at hh
  nlinarith

end RepulsiveChaos
