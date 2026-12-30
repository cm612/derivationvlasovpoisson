module

public import RieszChaos.ProofsB.InfoGram.OscillatoryStable
public import RieszChaos.Proofs.TbVol2

/-! # Frequency-independent compact support of the crossing regions -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric

theorem infoGram_velocity_slice_bound {b : Bool} {L ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/32) {v : Pos}
    (hv : v ∈ infoGram_velocitySlice b L ε) : ‖v‖ ≤ 2 := by
  have h0 : |v 0| ≤ ε := by
    apply abs_le.mpr
    have h : v 0 ∈ Icc (-ε) ε ∩
        {x : ℝ | 3/4 ≤ (if b then -1 else 1 : ℝ) * Real.cos (L*x)} := by
      simpa only [infoGram_sliceInterval,if_pos rfl,ite_true] using hv 0
    exact h.1
  have h2 : |v 2| ≤ ε := by
    apply abs_le.mpr
    have h : v 2 ∈ Icc (-ε) ε := by
      simpa [infoGram_sliceInterval,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] using hv 2
    exact h
  have h1 : |v 1| ≤ 1+ε := by
    apply abs_le.mpr
    cases b
    · have h : v 1 ∈ Icc (1-ε) (1+ε) := by
        simpa [infoGram_sliceInterval,show (1:Fin 3) ≠ 0 by decide] using hv 1
      exact ⟨by linarith [h.1],h.2⟩
    · have h : v 1 ∈ Icc (-1-ε) (-1+ε) := by
        simpa [infoGram_sliceInterval,show (1:Fin 3) ≠ 0 by decide] using hv 1
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
  apply (sq_le_sq₀ (norm_nonneg _) (show (0:ℝ) ≤ 2 by norm_num)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have h₀ := pow_le_pow_left₀ (abs_nonneg (v 0)) (h0.trans hε') 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg (v 2)) (h2.trans hε') 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg (v 1)) (h1.trans (by linarith : 1+ε ≤ 33/32)) 2
  simp only [sq_abs] at h₀ h₂ h₁
  linarith

theorem infoGram_oscillatory_box_support {L ε δ r : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/32) (hδ : δ ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {p : Phase × Phase} (hp : p ∈ infoGram_oscillatoryBox L ε δ r) :
    ‖p.1‖ ≤ 3 ∧ ‖p.2‖ ≤ 3 ∧ ‖p.1.2‖ ≤ 2 ∧ ‖p.2.2‖ ≤ 2 := by
  let e := infoGram_transverse infoGram_axis (p.1.2-p.2.2)
  have hbox : p.1.1 ∈ closedBall (0:Pos) 1 ∧ p.1.2 ∈ infoGram_velocitySlice false L ε ∧
      p.2.2 ∈ infoGram_velocitySlice true L ε ∧
      p.2.1 ∈ closedBall (p.1.1-r • e) (δ*r) := hp
  have hV := infoGram_velocity_slice_bound hε.le hε' hbox.2.1
  have hV' := infoGram_velocity_slice_bound hε.le hε' hbox.2.2.1
  have he : ‖e‖ = 1 := (infoGram_velocity_geometry L ε hε hε' hbox.2.1 hbox.2.2.1).2.2.1
  have hx : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp hbox.1
  have hx' : ‖p.2.1-(p.1.1-r • e)‖ ≤ δ*r := mem_closedBall_iff_norm.mp hbox.2.2.2
  have hrδ : δ*r ≤ 1 := (mul_le_mul_of_nonneg_right hδ hr).trans (by simpa using hr')
  have hE : ‖r • e‖ ≤ 1 := by rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg hr]; exact hr'
  have hX : ‖p.2.1‖ ≤ 3 := by
    have h₁ := norm_add_le (p.2.1-(p.1.1-r • e)) (p.1.1-r • e)
    rw [sub_add_cancel] at h₁
    linarith [norm_sub_le p.1.1 (r • e)]
  exact ⟨max_le (hx.trans (by norm_num)) (hV.trans (by norm_num)),
    max_le hX (hV'.trans (by norm_num)),hV,hV'⟩

/-- The initial crossing regions stay in the same fixed compact for all
large frequencies as long as the field bound is uniform. -/
theorem infoGram_oscillatory_initial_support {T σ t L CE ε δ r : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (hf : PathLossProfile T f)
    (hCE₀ : 0 ≤ CE)
    (hCE : ∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖ ≤ CE)
    (ht : 0 < t) (htT : t ≤ T) (ht₁ : t ≤ 1) (hσ : σ ∈ Icc 0 t)
    (hε : 0 < ε) (hε' : ε ≤ 1/32) (hδ : δ/2 ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {p : Phase × Phase} (hp : p ∈ infoGram_oscillatoryInitial D L ε δ σ r) :
    ‖p.1‖ ≤ 5+CE ∧ ‖p.2‖ ≤ 5+CE := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := infoGram_oscillatory_box_support hε hε' hδ hr hr' hp
  have A := tb_back_bound (D := D) hf htT ht₁ ht hCE₀ hCE hσ p.1 (by norm_num : (0:ℝ) ≤ 2) h₃
  have B := tb_back_bound (D := D) hf htT ht₁ ht hCE₀ hCE hσ p.2 (by norm_num : (0:ℝ) ≤ 2) h₄
  change ‖D.Φ σ 0 p.1‖ ≤ 3 at h₁
  change ‖D.Φ σ 0 p.2‖ ≤ 3 at h₂
  exact ⟨by linarith,by linarith⟩

end RieszChaos
