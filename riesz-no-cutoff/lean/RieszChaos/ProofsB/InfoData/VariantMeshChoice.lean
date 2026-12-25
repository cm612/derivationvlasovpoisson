module
public import RieszChaos.ProofsB.InfoData.VariantRetainedGeometricScales

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology

/-- One common dyadic sequence has an active block at every large N,
with the required posterior width and polynomial mesh restrictions.
The exponent is allowed to depend on the fixed regularity rank M. -/
theorem w1_variant_mesh_choice (M : ℕ) :
    ∃ c₀ : ℝ,0 < c₀ ∧ ∃ j : ℕ → ℕ,
      ∀ᶠ N : ℕ in atTop,
        let m : ℕ := 2^(j N+1)
        c₀*Real.log (N:ℝ) ≤ Real.log (m:ℝ) ∧
        2 ≤ m ∧ (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
        (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-(M+25:ℝ)) := by
  let δ : ℝ := min (1/20000) (1/(200*((M:ℝ)+25)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/20000 := min_le_left _ _
  have hδ₂ : δ*((M:ℝ)+25) ≤ 1/200 := by
    have H := min_le_right (1/20000:ℝ) (1/(200*((M:ℝ)+25)))
    dsimp [δ]
    apply (le_div_iff₀ (by positivity : 0 < (M:ℝ)+25)).mp
    exact H.trans_eq (by field_simp)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let y (N : ℕ) := δ*Real.log (N:ℝ)/Real.log 2
  let j (N : ℕ) := ⌊y N⌋₊
  have hyl : Tendsto y atTop atTop := by
    have hd : 0 < δ/Real.log 2 := div_pos hδ hlog2
    have H := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hd
    convert H using 1
    funext N
    unfold y
    simp only [Function.comp_apply]
    ring
  refine ⟨δ,hδ,j,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hyl.eventually_ge_atTop (1:ℝ)] with N hN hy
  have hN' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N:ℝ) := Real.log_pos hN'
  have hj₁ : y N < (j N:ℝ)+1 := Nat.lt_floor_add_one _
  have hj₂ : (j N:ℝ) ≤ y N := Nat.floor_le (by linarith)
  let m : ℕ := 2^(j N+1)
  have hm : 2 ≤ m := by
    unfold m
    rw [pow_succ]
    have H : 1 ≤ (2:ℕ)^(j N) := one_le_pow₀ (by decide)
    omega
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmlog : Real.log (m:ℝ)=((j N:ℝ)+1)*Real.log 2 := by
    unfold m
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  have hlow : δ*Real.log (N:ℝ) ≤ Real.log (m:ℝ) := by
    rw [hmlog]
    have H := mul_lt_mul_of_pos_right hj₁ hlog2
    have he : y N*Real.log 2=δ*Real.log (N:ℝ) := by unfold y; field_simp
    rw [he] at H
    exact H.le
  have hupper : Real.log (m:ℝ) ≤ 2*δ*Real.log (N:ℝ) := by
    rw [hmlog]
    have HH := mul_le_mul_of_nonneg_right (show (j N:ℝ)+1 ≤ 2*y N by linarith) hlog2.le
    have he : 2*y N*Real.log 2=2*δ*Real.log (N:ℝ) := by unfold y; field_simp
    rwa [he] at HH
  refine ⟨hlow,hm,?_,?_⟩
  · apply (Real.log_le_log_iff hm' (Real.rpow_pos_of_pos (zero_lt_one.trans hN') _)).mp
    rw [Real.log_rpow (zero_lt_one.trans hN')]
    exact hupper.trans (mul_le_mul_of_nonneg_right (by linarith) hlogN.le)
  · have hN0 : (0:ℝ) < N := zero_lt_one.trans hN'
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hm' _)).mp
    rw [Real.log_rpow hN0,Real.log_rpow hm']
    have H := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (M:ℝ)+25 by positivity)
    have H' := mul_le_mul_of_nonneg_right hδ₂ hlogN.le
    nlinarith only [H,H']

end RieszChaos.ProofsB
