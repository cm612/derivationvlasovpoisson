module

public import ChaosF.Section7.Proofs.PthThirdCatalogue
public import ChaosF.Section7.Proofs.PthThirdVelocity
public import ChaosF.Section7.Proofs.PthThirdDwell
public import ChaosF.Section7.Proofs.PthThirdTransfer
public import ChaosF.Section7.Proofs.PthShortGeometry

/-! # Simultaneous sparse contacts at both launches -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

def pth_third_hit (b : Bool) (p : ℝ × ℝ) (i k : Fin N) : Prop :=
  ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i k t).1‖ ≤ p.1 ∧
    ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i k t).2‖ ≤ p.2

def pth_third_big (b : Bool) (i k : Fin N) : Prop :=
  scTau N ^ 2 / powScale 19000 N < Tw F L b (Z (L.I.from' b)) (Icc F.α F.θ) i k

def pth_third_adj (S : Finset (Fin N)) (C : Finset Pos) (R : Finset (ℝ × ℝ)) (i j : Fin N) : Prop :=
  ∃ k ∈ (S.erase i).erase j, pth_short_close L Z C k ∧
    ∀ b, ∃ p ∈ R, pth_third_hit F L Z b p i k

def pth_third_drop (S : Finset (Fin N)) (C : Finset Pos) (R : Finset (ℝ × ℝ)) (i j : Fin N) :=
  pth_third_adj F L Z S C R i j ∨ pth_third_adj F L Z S C R j i

def pth_third_valid (S : Finset (Fin N)) (K e : ℝ) (R : Finset (ℝ × ℝ)) : Prop :=
  ∀ i j, RegPair F L Z K e S i j → ∀ k ∈ (S.erase i).erase j, ∀ a,
    pth_third_big F L Z a i k → ∀ b, ∃ p ∈ R, pth_third_hit F L Z b p i k

theorem pth_third_contacts (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ : ℝ) (hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hok : L.Ok F Λ₀) (hz : F.E.Solution Z)
    (S : Finset (Fin N)) (K e : ℝ) (he : 0 ≤ e) (hs : (1 + Real.exp (max 1 Cf)) * e ≤ 1/8)
    (hsmall : Cf * scTau N ^ 2 ≤ 1/16)
    (ha : 2048 * charge N * powScale 19000 N ≤ scTau N ^ 3)
    (hb : 2048 * powScale 19000 N ≤ powScale 20000 N) :
    ∃ R : Finset (ℝ × ℝ), (R.card : ℝ) ≤ 8 * logScale N ∧
      (∀ p ∈ R, pth_third_shell N p) ∧ pth_third_valid F L Z S K e R := by
  obtain ⟨R,hr,hr',h⟩ := pth_third_catalogue hN ha hb
  refine ⟨R,hr,hr',?_⟩
  intro i j hij k hk a hl b
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  obtain ⟨t,ht,ht'⟩ := pth_third_detect F _ (Z (L.I.from' a)) P Bs T pad Cf cf (hF a) hR hτ hsmall i k hl
  let X (w : Bool) := F.rel (L.I.from' w) (Z (L.I.from' w)) i k
  let Y (w : Bool) := max (scRf N) ‖(X w t).1‖
  let V (w : Bool) := max (Y w / scTau N) ‖(X w F.α).2‖
  obtain ⟨p,hp,hy,hv⟩ := h (Y a) (V a) (le_max_left _ _) (le_max_left _ _) ht'
  obtain ⟨hy',hv'⟩ := pth_third_transfer F L Z P Bs T pad Cf cf Λ₀ hN (hF false) hok hz
    S K e he hs i j hij k hk a b t ht
  refine ⟨p,hp,t,ht,(le_max_right _ _).trans (hy'.trans hy),?_⟩
  refine (pth_third_velocity F _ (Z (L.I.from' b)) P Bs T pad Cf cf (hF b) hτ hsmall i k t ht
    (Y b) (le_max_right _ _) (V b) (le_max_left _ _) (le_max_right _ _)).trans ?_
  change V b ≤ 2 * V a at hv'
  linarith

end ChaosF.Proofs
