module

public import ChaosF.Section7.Proofs.ArrTubeRequest
public import ChaosF.Section7.Proofs.ArrTubeFast

/-! # Transfer of relative velocity restrictions on slow tubes -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

theorem arr_tube_slow_transfer {F : Pred} {s pad Cf cf : ℝ} {N : ℕ}
    (h : arr_WindowSetup F s N pad Cf cf) {W W' : arr_Window}
    (hv : W.Valid F N) {y u : ℝ} (hy : scRf N ≤ y)
    (huy : y / scTau N ≤ u) (hu : u ≤ 1)
    {g : arr_Code} (hg : W.Code F.E N s g) (hg' : W'.Code F.E N s g)
    {z : Phase} (hz : arr_Window.Bounded N z) (hit : W.Hit F.E s y u z) :
    ∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s W'.w - F.E.φ t s z).1‖ ≤ 2*y ∧
      ‖(F.E.φ t s W'.w - F.E.φ t s z).2‖ ≤ 2*u := by
  obtain ⟨t,ht,hx,hv₀⟩ := hit
  have htt : t ∈ Icc F.α F.θ := ⟨hv.1.trans ht.1,ht.2.trans hv.2.2.1⟩
  have hn : (16 : ℝ) ≤ N := by exact_mod_cast h.pop
  have hn₀ : (0:ℝ) < N := by linarith
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hu₀ : 0 ≤ u := (norm_nonneg _).trans hv₀
  have hyu := ((div_le_iff₀ hτ).mp huy).trans (mul_le_of_le_one_right hu₀ h.short)
  have hw : ‖W.w.2‖ ≤ (N:ℝ)^2 := by
    have h₁ := arr_tube_vel h.env (h.in_time h.time) W.w t (h.in_time htt)
    have h₂ := arr_tube_vel h.env (h.in_time h.time) z t (h.in_time htt)
    have h₃ := norm_le_norm_sub_add W.w.2 (F.E.φ t s W.w).2
    rw [norm_sub_rev] at h₃
    rw [norm_sub_rev] at hv₀
    have h₄ : (3:ℝ)*N ≤ (N:ℝ)^2 := by nlinarith
    linarith only [h₁,h₂,h₃,h₄,norm_le_norm_sub_add (F.E.φ t s W.w).2 (F.E.φ t s z).2,
      norm_le_norm_sub_add (F.E.φ t s z).2 z.2,hv₀,hu,h.force,hz.2,h.speed]
  rcases hg with ⟨he,_,h₁,_⟩ | ⟨_,hf,_⟩
  case inr => exact (not_lt_of_ge hw hf).elim
  rcases hg' with ⟨_,_,h₂,_⟩ | ⟨he',_⟩
  case inr => simp [he] at he'
  obtain ⟨hp,hv',_⟩ := arr_tube_close h₁ h₂
  have hww : ‖W.w - W'.w‖ ≤ 2*tubeMesh N := by
    rw [Prod.norm_def]
    exact max_le hp hv'
  have hm : tubeMesh N ≤ 1/(N:ℝ) := by
    unfold tubeMesh
    exact one_div_le_one_div_of_le hn₀ (by
      rw [pow_succ]
      exact le_mul_of_one_le_left hn₀.le (one_le_pow₀ (by linarith)))
  have hflow := arr_tube_flow h.env (h.in_time h.time) (h.in_time htt)
    h.small (h.gap htt h.time) W.w W'.w
  have hf : ‖F.E.φ t s W.w - F.E.φ t s W'.w‖ ≤ y := by
    have he : (32:ℝ)/N = 32*(1/N) := by ring
    linarith only [he,hm,hflow,hww,h.mesh,hy,one_div_pos.mpr hn₀]
  rw [Prod.norm_def] at hf
  obtain ⟨hx',hv''⟩ := max_le_iff.mp hf
  refine ⟨t,htt,?_,?_⟩
  · change ‖(F.E.φ t s W'.w).1 - (F.E.φ t s z).1‖ ≤ _
    rw [norm_sub_rev,two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx hx')
  · change ‖(F.E.φ t s W'.w).2 - (F.E.φ t s z).2‖ ≤ _
    rw [norm_sub_rev,two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hv₀ (hv''.trans hyu))

end ChaosF.Proofs
