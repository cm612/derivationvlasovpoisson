module
public import RieszChaos.ProofsB.InfoData.VariantMeshChoice

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

/-- Reserve a factor four between the product-law width and the smooth
nonlinear active cube; the posterior lower width condition still holds
at every sufficiently large population. -/
theorem w1_variant_mesh_quarter (M : ℕ) :
    ∃ c₀ : ℝ,0<c₀ ∧ ∃ j : ℕ→ℕ,
      ∀ᶠ N : ℕ in atTop,
        let m : ℕ := 2^(j N+1)
        c₀*Real.log (N:ℝ)≤Real.log (m:ℝ) ∧
        2 ≤ m ∧ (m:ℝ)≤(N:ℝ)^((1:ℝ)/10000) ∧
        (N:ℝ)^(-(1:ℝ)/100)≤(m:ℝ)^(-(M+25:ℝ))/4 := by
  obtain ⟨c,hc,j,H⟩ := w1_variant_mesh_choice (M+100)
  refine ⟨c,hc,j,?_⟩
  filter_upwards [H] with N hN
  let m : ℕ := 2^(j N+1)
  obtain ⟨hlog,hm,hmN,ha⟩ := hN
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  refine ⟨hlog,hm,hmN,ha.trans ?_⟩
  have he : -((M+100:ℕ)+25:ℝ)=-(M+25:ℝ)-100 := by push_cast; ring
  rw [he,sub_eq_add_neg,Real.rpow_add hm0]
  have H' : (m:ℝ)^(-(100:ℝ))≤1/4 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num : 0<(2:ℝ)) hm2 (by norm_num)).trans ?_
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_left H' (Real.rpow_nonneg hm0.le _)).trans_eq (by ring)

end RieszChaos.ProofsB
