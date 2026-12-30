module

public import RieszChaos.ProofsB.InfoGram.EncounterNormal

/-! # Uniform crossing model along the Vlasov characteristics -/

@[expose] public section
namespace RieszChaos
open Set
open scoped InnerProductSpace RealInnerProductSpace

/-- From small position and velocity errors at the crossing time and a
bounded field, obtain the normalized straight-line error and the two
velocity-coordinate errors that feed the oscillatory score estimate. -/
theorem infoGram_encounter_flow_compare {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) (hf : PathLossProfile T f)
    {CE δ θ t r σ : ℝ} (hCE₀ : 0 ≤ CE)
    (hCE : ∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖ ≤ CE)
    (ht : t ≤ T) (hσ : σ ∈ Icc 0 t) (hr : 0 ≤ r) (hδθ : δ ≤ θ)
    (htol : 2*δ+2*CE*t ≤ θ)
    (z z' : Phase) (v v' e : Pos)
    (hv : ‖(Φ σ 0 z).2 - v‖ ≤ δ) (hv' : ‖(Φ σ 0 z').2-v'‖ ≤ δ)
    (hY : ‖(Φ σ 0 z).1-(Φ σ 0 z').1-r • e‖ ≤ δ*r)
    (s : ℝ) (hs : s ∈ Icc 0 t) :
    ‖(Φ s 0 z).1-(Φ s 0 z').1-(r • e+(s-σ) • (v-v'))‖ ≤ θ*(r+|s-σ|) ∧
    |(Φ s 0 z).2 0 - v 0| ≤ CE*t+δ ∧ |(Φ s 0 z').2 0 - v' 0| ≤ CE*t+δ := by
  have h := tb_Y_bound hΦ hf ht hCE₀ hCE z z' v v' e hv hv' hY hs hσ
  rw [Real.norm_eq_abs] at h
  refine ⟨h.trans ?_,?_⟩
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hδθ hr)
      (mul_le_mul_of_nonneg_right htol (abs_nonneg _))
  have hvcoord (q : Phase) (u : Pos) (hq : ‖(Φ σ 0 q).2-u‖ ≤ δ) :
      |(Φ s 0 q).2 0 - u 0| ≤ CE*t+δ := by
    have hvtem := (tb_vel_lip hΦ hf ht hCE q hs hσ).trans
      (mul_le_mul_of_nonneg_left (tb_abs_sub_le hs hσ) hCE₀)
    have hm := norm_sub_le ((Φ s 0 q).2-(Φ σ 0 q).2) (u-(Φ σ 0 q).2)
    rw [norm_sub_rev u] at hm
    have heq : (Φ s 0 q).2-u = ((Φ s 0 q).2-(Φ σ 0 q).2)-(u-(Φ σ 0 q).2) := by abel
    have hc := PiLp.norm_apply_le ((Φ s 0 q).2-u) 0
    change |(Φ s 0 q).2 0 - u 0| ≤ ‖(Φ s 0 q).2-u‖ at hc
    exact by rw [heq] at hc; linarith
  exact ⟨hvcoord z v hv,hvcoord z' v' hv'⟩

/-- Ideal crossing geometry gives time separation and the crossing-radius
upper bound without using the score or an integral estimate. -/
theorem infoGram_encounter_separation (Y : ℝ → Pos) (e w : Pos) {θ r : ℝ}
    (hθ : θ ≤ 1/4) (hr : 0 < r) (he : ‖e‖ = 1)
    (hor : ⟪e,w⟫_ℝ = 0) (hw : 1 ≤ ‖w‖)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : ∀ s ∈ Icc (-a) b, ‖Y s-(r • e+s • w)‖ ≤ θ*(r+|s|)) :
    (∀ s ∈ Icc (-a) b, (r+|s|)/4 ≤ ‖Y s‖) ∧ ‖Y 0‖ ≤ 2*r := by
  constructor
  · intro s hs
    have h := tb_Y0_lower r s ‖w‖ hr.le hw e w he hor rfl
    have hy := norm_sub_norm_le (r • e+s • w) (Y s)
    rw [norm_sub_rev] at hy
    have hθ' := mul_le_mul_of_nonneg_right hθ (show 0 ≤ r+|s| by positivity)
    linarith [hY s hs]
  · have h := hY 0 ⟨by linarith, hb⟩
    rw [zero_smul,add_zero,abs_zero,add_zero] at h
    have h' := norm_sub_norm_le (Y 0) (r • e)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,he,mul_one] at h'
    linarith [mul_le_mul_of_nonneg_right hθ hr.le]

end RieszChaos
