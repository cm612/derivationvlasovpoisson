module

public import RieszChaos.ProofsB.Dense.TwoBallBuffer
public import RieszChaos.ProofsB.Dense.DiagonalRadialDefs

/-! # Buffered crossings land in the same two groups used for upper bounds -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric

/-- The exact two retained groups in a phase lattice. -/
noncomputable def denseVelocityGroup (C : Finset Phase) (v : Pos) (ξ : ℝ) : Finset Phase :=
  C.filter fun a=>‖a.2-v‖≤(3/2)*ξ

/-- Buffered centres are retained, at the sharper radius 3ξ/2. -/
theorem dense_buffered_velocity_centre (Φ : Phase→Phase) {v : Pos} {ξ : ℝ}
    (C : Finset Phase) {p z : Phase} (hz : z∈C)
    (hclose : dist z p≤ξ/4) (hdrift : ‖(Φ p).2-p.2‖≤ξ/4) (hv : ‖(Φ p).2-v‖≤ξ) :
    z∈denseVelocityGroup C v ξ := by
  classical
  apply Finset.mem_filter.2
  refine ⟨hz,?_⟩
  have hD := (norm_snd_le (z-p)).trans (by
    simpa only [dist_eq_norm] using hclose)
  have h := norm_add_le (z.2-p.2) (p.2-(Φ p).2+((Φ p).2-v))
  have h' := norm_add_le (p.2-(Φ p).2) ((Φ p).2-v)
  rw [norm_sub_rev p.2] at h'
  rw [show z.2-p.2+(p.2-(Φ p).2+((Φ p).2-v))=z.2-v by abel] at h
  exact (h.trans (add_le_add hD (h'.trans (add_le_add hdrift hv)))).trans_eq (by ring)

/-- A full product support from one retained group has physical velocity
radius strictly below 2ξ, hence relative velocity strictly below 4ξ. -/
theorem dense_retained_velocity_cell {Φ : Phase→Phase} {a b : Phase} {v : Pos}
    {ξ ρ : ℝ} (hρ : ρ≤ξ/4)
    {p : Phase×Phase} (hp : p∈ball a ρ ×ˢ ball b ρ)
    (ha : ‖a.2-v‖≤(3/2)*ξ) (hb : ‖b.2-v‖≤(3/2)*ξ)
    (hV₁ : ‖(Φ p.1).2-p.1.2‖≤ξ/4) (hV₂ : ‖(Φ p.2).2-p.2.2‖≤ξ/4) :
    (Φ p.1).2∈ball v (2*ξ) ∧ (Φ p.2).2-(Φ p.1).2∈ball (0:Pos) (4*ξ) := by
  have h (q c : Phase) (hq : q∈ball c ρ) (hc : ‖c.2-v‖≤(3/2)*ξ)
      (hv : ‖(Φ q).2-q.2‖≤ξ/4) : ‖(Φ q).2-v‖<2*ξ := by
    have Hd := (norm_snd_le (q-c)).trans_lt (by simpa only [mem_ball,dist_eq_norm] using hq)
    rw [Prod.snd_sub] at Hd
    have H := norm_add_le ((Φ q).2-q.2) (q.2-c.2+(c.2-v))
    have H' := norm_add_le (q.2-c.2) (c.2-v)
    rw [show (Φ q).2-q.2+(q.2-c.2+(c.2-v))=(Φ q).2-v by abel] at H
    have hStrict : ‖q.2 - c.2‖ + ‖c.2 - v‖ < ξ/4+(3/2)*ξ :=
      add_lt_add_of_lt_of_le (Hd.trans_le hρ) hc
    exact (H.trans_lt (add_lt_add_of_le_of_lt hv (H'.trans_lt hStrict))).trans_eq (by ring)
  have h₁ := h p.1 a hp.1 ha hV₁
  have h₂ := h p.2 b hp.2 hb hV₂
  refine ⟨by simpa only [mem_ball,dist_eq_norm] using h₁,?_⟩
  rw [mem_ball,dist_zero_right]
  have H := norm_add_le ((Φ p.2).2-v) (v-(Φ p.1).2)
  rw [sub_add_sub_cancel,norm_sub_rev v] at H
  linarith

end RieszChaos.ProofsB
