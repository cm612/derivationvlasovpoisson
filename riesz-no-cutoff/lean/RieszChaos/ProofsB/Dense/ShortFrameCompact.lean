module

public import RieszChaos.ProofsB.Dense.ShortFrameVelocity
public import RieszChaos.Proofs.TbGrid

/-! # The supported short-frame cells stay in a common spatial ball -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric

/-- Spatial confinement of the actual short-time flow, for all
centres and points in their true pupil balls. -/
theorem dense_short_frame_grid_compact {T R B : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    (hT : 0 < T) (hB : 0 ≤ B) (hField : ∀ s∈softTimeInterval T,∀ x : Pos, ‖rieszField 2 f s x‖ ≤ B)
    (hR : 0 ≤ R) {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s∈softTimeInterval T) (hs1 : s ≤ 1)
    {a p : Phase} (ha : a∈tbCentres R m) (hp : p∈ball a (1/(2*(m:ℝ)))) :
    (Φ s 0 p).1∈closedBall (0:Pos) (4*R+10+B) := by
  let X (r : ℝ) := (Φ r 0 p).1
  have h0 : (0:ℝ)∈softTimeInterval T := ⟨le_rfl,hT.le⟩
  have ha' : ‖a‖ ≤ 2*R+4 := by simpa [mem_closedBall] using tb_centres_mem_ball hR hm ha
  have hp' : ‖p-a‖ < 1/(2*(m:ℝ)) := by simpa only [mem_ball,dist_eq_norm] using hp
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 1/(2*(m:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hab : ‖p‖ ≤ 2*R+5 := by
    have h := (norm_add_le (p-a) a)
    rw [sub_add_cancel] at h
    linarith
  have hvel (r : ℝ) (hr : r∈Icc 0 s) : ‖(Φ r 0 p).2‖ ≤ 2*R+5+B := by
    have hrT : r∈softTimeInterval T := ⟨hr.1,hr.2.trans hs.2⟩
    have H₁ := dense_short_frame_velocity_move H hField h0 hrT p
    rw [sub_zero,abs_of_nonneg hr.1] at H₁
    have H₂ := norm_add_le ((Φ r 0 p).2-p.2) p.2
    rw [sub_add_cancel] at H₂
    have hBr := mul_le_of_le_one_right hB (hr.2.trans hs1)
    linarith [norm_snd_le p]
  have hDer (r : ℝ) (hr : r∈Icc 0 s) :
      HasDerivWithinAt X (Φ r 0 p).2 (Icc 0 s) r :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r
      ((H.deriv r ⟨hr.1,hr.2.trans hs.2⟩ 0 h0 p).mono (Icc_subset_Icc_right hs.2))
  have hh := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDer hvel ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩
  change ‖(Φ s 0 p).1-(Φ 0 0 p).1‖ ≤ (2*R+5+B)*‖s-0‖ at hh
  rw [H.identity 0 h0,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at hh
  have hmove := hh.trans (mul_le_of_le_one_right (by positivity) hs1)
  have htri := norm_add_le ((Φ s 0 p).1-p.1) p.1
  rw [sub_add_cancel] at htri
  rw [mem_closedBall,dist_zero_right]
  linarith [norm_fst_le p]

end RieszChaos.ProofsB
