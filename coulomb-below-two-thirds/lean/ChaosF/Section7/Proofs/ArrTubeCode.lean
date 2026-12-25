module

public import ChaosF.Section7.Proofs.ArrTubeRequest

/-! # Encoding windows that meet marks in the phase box -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

theorem arr_window_code {F : Pred} {s pad Cf cf : ℝ} {N : ℕ}
    (h : arr_WindowSetup F s N pad Cf cf) {W : arr_Window} {y u : ℝ}
    (hy : y ≤ N) (hl : W.Live F N s y u) :
    ∃ g ∈ arr_codes N, W.Code F.E N s g := by
  obtain ⟨⟨hl,horder,hr,hlen⟩,z,⟨hz,hzv⟩,t,ht,htz,_⟩ := hl
  have hn16 : (16:ℝ) ≤ N := by exact_mod_cast h.pop
  have hn : 2 ≤ N := by have := h.pop; omega
  have hn₂ : (16:ℝ)*N ≤ (N:ℝ)^2 := by nlinarith
  have hn₃ : (16:ℝ)*N^2 ≤ (N:ℝ)^3 := by
    rw [show (N:ℝ)^3=(N:ℝ)*(N:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_right hn16 (sq_nonneg (N:ℝ))
  have hll : W.l ∈ Icc F.α F.θ := ⟨hl,horder.trans hr⟩
  have hrr : W.r ∈ Icc F.α F.θ := ⟨hl.trans horder,hr⟩
  have htt : t ∈ Icc F.α F.θ := ⟨hl.trans ht.1,ht.2.trans hr⟩
  have htime (v) (hv : v ∈ Icc F.α F.θ) : |v| ≤ 4*(N:ℝ)^3 := by
    rw [abs_of_nonneg (h.in_time hv).1]
    linarith only [(h.in_time hv).2,h.horizon,hn16,hn₂,hn₃]
  have hc := h.env.data.C_pos
  have hT := h.env.data.T_pos
  have hdisp (w : Phase) :
      ‖(F.E.φ t s w).1-w.1‖ ≤ ‖w.2‖ + Cf*F.E.T := by
    have hd := out_ref_position_modulus h.env (h.in_time h.time) w (h.in_time htt) (h.in_time h.time)
    rw [h.env.flow.self _ (show s ∈ paddedWindow F.E.T pad from ⟨by linarith [h.env.data.pad_pos,(h.in_time h.time).1], by linarith [h.env.data.pad_pos,(h.in_time h.time).2]⟩)] at hd
    exact hd.trans (mul_le_of_le_one_right (by positivity) ((h.gap htt h.time).trans h.short))
  have htB : ‖(F.E.φ t s W.w).1‖ ≤ (N:ℝ)^3+3*N := by
    have hx := norm_le_norm_sub_add (F.E.φ t s W.w).1 (F.E.φ t s z).1
    rw [norm_sub_rev] at hx
    linarith only [hx,htz,hy,norm_le_norm_sub_add (F.E.φ t s z).1 z.1,
      hdisp z,hzv,h.speed,h.force,(norm_fst_le z).trans hz]
  by_cases hw : ‖W.w.2‖ ≤ (N:ℝ)^2
  · have hx : ‖W.w.1‖ ≤ 4*(N:ℝ)^3 := by
      have hb := norm_le_norm_sub_add W.w.1 (F.E.φ t s W.w).1
      rw [norm_sub_rev] at hb
      linarith only [hdisp W.w,hw,htB,hb,hn₃,hn₂,hn16,h.force]
    have hv : ‖W.w.2‖ ≤ 4*(N:ℝ)^3 := by linarith only [hw,hn₃,hn₂,hn16]
    obtain ⟨i,hi,h₁⟩ := arr_tube_code hn _ _ _ hx hv (htime _ hll)
    obtain ⟨j,hj,h₂⟩ := arr_tube_code hn _ _ _ hx hv (htime _ hrr)
    exact ⟨(false,i,j),Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨hi,hj⟩⟩,Or.inl ⟨rfl,hw,h₁,h₂⟩⟩
  · have hdt : (W.r-W.l)*‖W.w.2‖ ≤ 1 := by
      linarith only [hlen,h.short,horder]
    have hx : ‖(F.E.φ W.l s W.w).1‖ ≤ 4*(N:ℝ)^3 := by
      have hb := norm_le_norm_sub_add (F.E.φ W.l s W.w).1 (F.E.φ t s W.w).1
      have hf := out_ref_position_modulus h.env (h.in_time h.time) W.w (h.in_time hll) (h.in_time htt)
      have hlag : |W.l-t| ≤ W.r-W.l := by rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]; linarith [ht.2]
      have hj := mul_le_mul_of_nonneg_left hlag (norm_nonneg W.w.2)
      have hk := mul_le_of_le_one_right (mul_nonneg hc.le hT.le) ((h.gap hll htt).trans h.short)
      linarith only [hb,hf,hj,hk,htB,hdt,h.force,hn₃,hn₂,hn16]
    have hv : ‖(W.r-W.l) • W.w.2‖ ≤ 4*(N:ℝ)^3 := by
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr horder)]
      linarith only [hdt,hn₃,hn₂,hn16]
    obtain ⟨i,hi,h₁⟩ := arr_tube_code hn _ _ _ hx hv (htime _ hll)
    exact ⟨(true,i,i),Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨hi,hi⟩⟩,Or.inr ⟨rfl,lt_of_not_ge hw,h₁⟩⟩

end ChaosF.Proofs
