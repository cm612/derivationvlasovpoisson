module

public import ChaosF.Section7.Proofs.PthCompareSelect

/-! # Monotonicity of the array tests in their output constants -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

variable {N : ℕ} {F : Pred} {L : Restart N} {χ : ℝ → ℝ} {back : Bool} {Z : Config N}
  {κ Λ A B c d : ℝ} {S₀ S : Finset (Fin N)}

private theorem arr_tau_nonneg (N : ℕ) : 0 ≤ scTau N := by unfold scTau powScale; positivity
private theorem arr_rho_nonneg (N : ℕ) : 0 ≤ scRho N := by unfold scRho powScale; positivity
private theorem arr_charge_nonneg (N : ℕ) : 0 ≤ charge N := by unfold charge; positivity
private theorem arr_ff_nonneg (N : ℕ) : 0 ≤ ff N := by
  have := arr_tau_nonneg N
  unfold ff
  positivity

theorem arr_visits_mono (hh : 0 ≤ L.I.h) (hab : A ≤ B)
    (h : Visits F L back Z (ypos F L back Z) κ A S) :
    Visits F L back Z (ypos F L back Z) κ B S := by
  have ht := arr_tau_nonneg N
  refine ⟨h.speed,fun i hi => (h.degree i hi).trans hab,?_,?_,?_⟩
  · intro z hz
    have hz₀ : 0 ≤ z := (show 0 ≤ F.E.ε N by unfold Env.ε coreRadius; positivity).trans hz.1
    exact (h.sum z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity))
  · intro z hz
    exact (h.square z hz).trans (mul_le_mul_of_nonneg_right hab ht)
  · intro z hz x
    exact (h.ball z hz x).trans (mul_le_mul_of_nonneg_right hab (by positivity))

theorem arr_tubes_mono (hh : 0 ≤ L.I.h) (hab : A ≤ B)
    (h : Tubes F L back Z (ypos F L back Z) κ A S) :
    Tubes F L back Z (ypos F L back Z) κ B S := by
  have ht := arr_tau_nonneg N
  have hf := arr_ff_nonneg N
  have hq := arr_charge_nonneg N
  have hf₀ : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hmin (u : ℝ) : 0 ≤ min 1 (u^4) := le_min zero_le_one (by positivity)
  refine ⟨?_,?_,fun i hi => (h.row i hi).trans hab,fun k => (h.col k).trans hab,?_⟩
  · intro w y u t₁ t₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have := hmin u
    exact (h.coarse w y u t₁ t₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans
      (mul_le_mul_of_nonneg_right hab (by positivity))
  · intro z hz w y u t₁ t₂ h₁ h₂ h₃ h₄ h₅ h₆
    have hy₀ := hf₀.trans h₅
    have := hmin u
    refine (h.weighted z hz w y u t₁ t₂ h₁ h₂ h₃ h₄ h₅ h₆).trans
      (mul_le_mul_of_nonneg_right hab ?_)
    split_ifs <;> positivity
  · intro z hz x y u h₁ h₂ h₃ h₄
    have := hmin u
    exact (h.sparse z hz x y u h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_right hab (by positivity))

theorem arr_prop_mono (hN : 2 ≤ N) (hh : 0 ≤ L.I.h) (hd : 0 ≤ L.I.d)
    (hab : A ≤ B) (hc : d ≤ c)
    (h : PropSums F L χ back Z (ypos F L back Z) κ Λ A c S₀ S (Icc F.α F.θ)) :
    PropSums F L χ back Z (ypos F L back Z) κ Λ B d S₀ S (Icc F.α F.θ) := by
  have ht := arr_tau_nonneg N
  have hq := arr_charge_nonneg N
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have ha₀ : 0 ≤ a0 L.I.d N := by unfold a0 scD likelihoodScale; positivity
  have hf₀ : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hbud : 0 ≤ N * scTau N^3 * L.sq := by positivity
  refine ⟨fun z hz => (h.ext z hz).trans (mul_le_mul_of_nonneg_right hab hbud),
    fun z hz => (h.near z hz).trans (mul_le_mul_of_nonneg_right hab hbud),
    fun z hz => (h.partner z hz).trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _)),
    fun z hz => (h.repeated z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity)),?_⟩
  intro z hz sl hsl
  exact (h.mat z hz sl hsl).trans
    (add_le_add (mul_le_mul_of_nonneg_right hab (by positivity))
      (div_le_div_of_nonneg_right (pth_tiny_mono (L := L) hN hh hc) ht))

theorem arr_strong_mono (hN : 2 ≤ N) (hh : 0 ≤ L.I.h) (hab : A ≤ B) (hc : d ≤ c)
    (h : StrongEdges F L back Z (ypos F L back Z) κ Λ A c S₀ S) :
    StrongEdges F L back Z (ypos F L back Z) κ Λ B d S₀ S := by
  have hsmall := pth_tiny_mono (L := L) hN hh hc
  exact ⟨fun z hz => (h.third z hz).trans hsmall,
    fun z hz => (h.partner z hz).trans hsmall,
    fun z hz => (h.source z hz).trans hsmall,
    fun z hz => (h.direct z hz).trans (mul_le_mul_of_nonneg_right hab hh)⟩

theorem arr_mark_mono (hh : 0 ≤ L.I.h) (hh' : 0 ≤ L.h') (hab : A ≤ B)
    (h : MarkSums F L back Z (ypos F L back Z) κ A S₀ S) :
    MarkSums F L back Z (ypos F L back Z) κ B S₀ S := by
  have ht := arr_tau_nonneg N
  have hρ := arr_rho_nonneg N
  have hq := arr_charge_nonneg N
  have hf₀ : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hf' : 0 ≤ L.f' := by unfold Restart.f'; positivity
  have hum : 0 ≤ scum N := by unfold scum scu0 powScale; positivity
  refine ⟨fun z hz => (h.count z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity)),
    fun ho z hz => (h.slow ho z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity)),
    fun z hz => (h.edge z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity)),
    fun z hz => (h.fourth z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity)),
    fun z hz => (h.third z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity)),
    fun z hz => (h.partner z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity))⟩

theorem arr_mult_mono (hN : 2 ≤ N) (hh : 0 ≤ L.I.h) (hℓ : 0 ≤ L.ℓ)
    (hab : A ≤ B) (hc : d ≤ c)
    (h : MultSums F L back Z (ypos F L back Z) κ Λ A c S₀ S) :
    MultSums F L back Z (ypos F L back Z) κ Λ B d S₀ S := by
  have hρ := arr_rho_nonneg N
  have hf := arr_ff_nonneg N
  refine ⟨fun z hz => (h.count z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity)),
    fun z hz => (h.strong z hz).trans (pth_tiny_mono (L := L) hN hh hc)⟩

theorem arr_coarse_mono {s r : ℝ} (hab : A ≤ B) (h : F.Coarse s Z r A S) :
    F.Coarse s Z r B S := by
  have ht := arr_tau_nonneg N
  have hρ := arr_rho_nonneg N
  have hq := arr_charge_nonneg N
  have hf := arr_ff_nonneg N
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hj : 0 ≤ jStar N := by unfold jStar; positivity
  have hg : 0 ≤ gg N := by unfold gg; positivity
  have hz : 0 ≤ gz 16 N := by unfold gz; positivity
  exact ⟨h.missing.trans (mul_le_mul_of_nonneg_right hab hp),h.closed,
    fun i hi => (h.comp i hi).trans hab,h.speed,
    fun i hi => (h.rows i hi).trans hab,fun k => (h.cols k).trans hab,h.disp,
    h.sumJ.trans (mul_le_mul_of_nonneg_right hab (by positivity)),
    h.sumB.trans (mul_le_mul_of_nonneg_right hab (by positivity)),
    h.sumC.trans (mul_le_mul_of_nonneg_right hab (by positivity))⟩

end ChaosF.Proofs
