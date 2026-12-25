module

public import ChaosF.Section7.Proofs.PthShortKernel
public import ChaosF.Section7.Proofs.PthShortGeometry

/-! # The common far force for physical, reference and exterior comparisons -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}
variable {C : Finset Pos}

noncomputable def pth_short_diff (a : Bool) (i k : Fin N) (u : ℝ) : ℝ :=
  ‖F.E.K N ((Z u i).1 - (Z u k).1) -
    F.E.K N ((L.I.ref F.E Z a u i).1 - (L.I.ref F.E Z a u k).1)‖

noncomputable def pth_short_g (b : Bool) (i : Fin N) (x : Pos) : ℝ :=
  ((max L.I.h ‖(Z (L.I.from' b) i).1 - x‖)^3)⁻¹

theorem pth_short_pair (Bs : ℕ → ℝ) (hE : F.E.Good pad Cf cf) (hχ : RadialCutoff χ)
    (hK : IsTrunc Bs (scRf N) F.KR) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hd : 0 < L.I.d) (hdh : L.I.d ≤ L.I.h)
    (hed : F.E.ε N ≤ L.I.d/4) (hr : scRf N ≤ L.I.h)
    (hδ : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.h)
    (hlog : 2 + logScale N^2 + Cf ≤ logScale N^3/8)
    (hM : 8 ≤ logScale N^3)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hcov : ∀ k ∈ Sᶜ, ∀ u ∈ Icc L.I.a L.I.b,
      (∃ v ∈ C, ‖(Z u k).1 - v‖ ≤ L.I.h) ∧
      ∀ a, ∃ v ∈ C, ‖(L.I.ref F.E Z a u k).1 - v‖ ≤ L.I.h)
    (b a : Bool) (i : Fin N) (hi : i ∈ S) (hf : pth_short_far L Z C i)
    (k : Fin N) (hk : k ∈ Sᶜ) (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
    let X := (Z u i).1 - (Z u k).1
    let Y := (L.I.ref F.E Z a u i).1 - (L.I.ref F.E Z a u k).1
    let K := outForce χ F.E.ζ (F.E.ε N) L.I.d
    F.KR Y = F.E.K N Y ∧ K X = F.E.K N X ∧ K Y = F.E.K N Y ∧
    pth_short_diff F L Z a i k u ≤
      32 * (L.I.h + ‖(Z u k).1 - (L.I.ref F.E Z a u k).1‖) *
        (pth_short_g L Z b i (Z u k).1 + pth_short_g L Z b i (L.I.ref F.E Z a u k).1) := by
  intro X Y K
  obtain ⟨v,hv,hv'⟩ := (hcov k hk u hu).1
  obtain ⟨w,hw,hw'⟩ := (hcov k hk u hu).2 a
  have hm := pth_short_move F L Z hE ht hh hh₁ h hδ hlog b i hi u hu
  have hx := pth_short_gap _ _ _ _ hh hM hm.1 hv' (lt_of_not_ge fun h' => hf ⟨b,v,hv,h'⟩)
  have hy := pth_short_gap _ _ _ _ hh hM (hm.2 a) hw' (lt_of_not_ge fun h' => hf ⟨b,w,hw,h'⟩)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have ha := pth_short_kernel F Bs χ hχ hE.cut hK _ _ hε hed hd hdh hr _ hx.1
  have hb := pth_short_kernel F Bs χ hχ hE.cut hK _ _ hε hed hd hdh hr _ hy.1
  refine ⟨hb.2.1,ha.2.2,hb.2.2,?_⟩
  unfold pth_short_diff
  rw [ha.1,hb.1]
  exact pth_short_secant _ _ _ _ _ hh
    ((h.list.contact.error i ((h.tests b).sub hi) u hu a).trans hδ) hx.1 hy.1 hx.2 hy.2

end ChaosF.Proofs
