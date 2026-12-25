module

public import ChaosF.Section7.Proofs.PthShortSymm
public import ChaosF.Section7.Proofs.ArrStepBound

/-! # Retained pairs for both short-step errors -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}
variable {C : Finset Pos}

theorem pth_short_retained (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hχ : RadialCutoff χ) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hd : 0 < L.I.d) (hdh : L.I.d ≤ L.I.h)
    (hed : F.E.ε N ≤ L.I.d/4) (hr : scRf N ≤ L.I.h)
    (hδ : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.h)
    (hlog : 2 + logScale N^2 + Cf ≤ logScale N^3/8)
    (hM : 8 ≤ logScale N^3)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hcov : ∀ k ∈ Sᶜ, ∀ u ∈ Icc L.I.a L.I.b,
      (∃ v ∈ C, ‖(Z u k).1 - v‖ ≤ L.I.h) ∧
      ∀ a, ∃ v ∈ C, ‖(L.I.ref F.E Z a u k).1 - v‖ ≤ L.I.h)
    (hΛ : 0 ≤ Λ₁) (K e : ℝ) (miss : Bool) (b : Bool) (z : ℝ)
    (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    pth_total S (Kept F L Z K e S (pth_short_drop L Z C)) (fun i j =>
      pth_W F L Z U κ b z i j * pth_short_error F L Z χ S₀ S miss b z i j) ≤
      8 * scTau N * (L.I.h * ((64 * charge N * pth_short_B L Λ₁ z) *
        ((2 + |Cf|) * L.I.h * (Λ₁ * L.I.P)))) := by
  let Q := Kept F L Z K e S (pth_short_drop L Z C)
  let W := pth_W F L Z U κ b z
  let D := fun a i => ∑ k ∈ Sᶜ, L.I.fdiff F.E Z (F.E.K N) a i k
  have hE := (hF b).env
  have hK := (hF b).ok.trunc
  have hQ (i j) (hq : Q i j) : pth_short_far L Z C i := fun h' => hq.1 (Or.inl h')
  have hs (i j) (hq : Q i j) : Q j i :=
    ⟨fun h' => hq.1 (Or.symm h'), (pth_compare_symm F L Z S K e i j ⟨not_false,hq.2⟩).2⟩
  have hw i j : 0 ≤ W i j := by unfold W pth_W Ww charge; split <;> positivity
  obtain ⟨_,hℓ,hτ,hτ₁⟩ := pth_regular_flow_scales hN L h.ok.level
  have hτp := (hh.trans_le hℓ).trans_le hτ
  have hl := zero_le_one.trans (st_logScale_one hN)
  have hp := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans h.ok.allow.1
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hB : 0 ≤ pth_short_B L Λ₁ z := by unfold pth_short_B; positivity
  have hb := pth_short_column F L Z χ P Bs T pad Cf cf hN hF h hh hh₁ hr hΛ hτp hτ₁ b z hz Q
  unfold pth_short_error
  refine pth_short_symm L S Q hs W hw (pth_prop_weight_symm F L Z U κ z b)
    (hh.le.trans hℓ) hτ D _ (by positivity) ?_ _ ?_
  · intro a
    exact pth_short_integral F L Z hE hN ht h.sol S Q W _ (by positivity)
      a (pth_short_point F L Z χ Bs hE hχ hK hN ht hh hh₁ hd hdh hed hr hδ hlog hM
        h hcov W hw Q hQ b _ hB hb a)
  · intro i hi j hj hij
    have H := arr_step_bound F L Z χ Bs hE hχ hK hN ht hh hh₁ hd hdh hed hr hδ hlog hM h hcov b b
    have hi' := H i hi (hQ i j hij) j hj
    have hj' := H j hj (hQ j i (hs i j hij)) i hi
    split
    · rw [Finset.sum_add_distrib]
      exact add_le_add hi'.2 hj'.2
    · refine le_trans (le_of_eq ?_) (add_le_add hi'.1 hj'.1)
      ring

end ChaosF.Proofs
