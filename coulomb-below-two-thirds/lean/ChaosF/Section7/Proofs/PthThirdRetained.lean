module

public import ChaosF.Section7.Proofs.PthShortSymm
public import ChaosF.Section7.Proofs.PthThirdCollapse
public import ChaosF.Section7.Proofs.PthThirdColumn
public import ChaosF.Section7.Proofs.ArrStepBound

/-! # Large third-label interactions on retained pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}
variable {C : Finset Pos}

theorem pth_third_retained (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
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
    (hΛ : 0 ≤ Λ₁) (K e : ℝ) (b : Bool) (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hs : L.I.Scales) (R : Finset (ℝ × ℝ)) (hR : (R.card : ℝ) ≤ 8 * logScale N)
    (hp : ∀ p ∈ R, pth_third_shell N p) (hv : pth_third_valid F L Z S K e R) :
    let D (k : Fin N) := ∑ a : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ k
    pth_total S (Kept F L Z K e S (pth_third_drop F L Z S C R)) (fun i j =>
      pth_W F L Z U κ b z i j * (scTau N *
        ∑ k ∈ ((S.erase i).erase j).filter (pth_third_big F L Z b i), pth_third_T F L Z b i k * D k)) ≤
      4 * scTau N * (L.I.h * ((64 * charge N * pth_third_B L z Λ₁) *
        ((2 + |Cf|) * L.I.h * (Λ₁ * L.I.P)))) := by
  intro D
  let Q := Kept F L Z K e S (pth_third_drop F L Z S C R)
  let W := pth_W F L Z U κ b z
  let A := pth_third_T F L Z b
  let H := pth_third_big F L Z b
  let X := pth_short_far L Z C
  let J := fun k (_ : Fin N) => X k
  have hE := (hF b).env
  have hK := (hF b).ok.trunc
  have hw i j : 0 ≤ W i j := by unfold W pth_W Ww charge; split <;> positivity
  have hfar : ∀ i j, Q i j → ∀ k ∈ (S.erase i).erase j, H i k → X k := by
    intro i j hij k hk hb hc
    exact hij.1 (Or.inl ⟨k,hk,hc,hv i j hij.2.2 k hk b hb⟩)
  obtain ⟨V,hV,heq⟩ := pth_third_collapse S Q W A H X hw (pth_third_nonneg F L Z b hN) hfar
  have hb (x : Pos) : pth_total S J (fun k j => V k j * pth_short_g L Z b k x) ≤
      pth_third_B L z Λ₁ :=
    le_trans (le_of_eq (heq (fun k => pth_short_g L Z b k x)).symm)
      (pth_third_column F L Z U S κ b z hN hs hh hz Λ₁ hΛ (h.tests b).tubes R hR hp K e hv C x)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl := zero_le_one.trans (st_logScale_one hN)
  have hpp := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans h.ok.allow.1
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hB : 0 ≤ pth_third_B L z Λ₁ := by unfold pth_third_B; positivity
  let Y := fun a i => ∑ k ∈ Sᶜ, L.I.fdiff F.E Z (F.E.K N) a i k
  let B := L.I.h * ((64 * charge N * pth_third_B L z Λ₁) * ((2 + |Cf|) * L.I.h * (Λ₁ * L.I.P)))
  have hi (a) : pth_total S J (fun k j => V k j * Y a k) ≤ B :=
    pth_short_integral F L Z hE hN ht h.sol S J V _ (by positivity)
      a (pth_short_point F L Z χ Bs hE hχ hK hN ht hh hh₁ hd hdh hed hr hδ hlog hM
        h hcov V hV J (fun _ _ hh' => hh') b _ hB hb a)
  calc
    _ = scTau N * pth_total S J (fun k j => V k j * D k) := by
      rw [← heq D, ← pth_total_mul]
      apply congrArg (pth_total S Q)
      funext i j
      exact mul_left_comm _ _ _
    _ ≤ scTau N * pth_total S J (fun k j => 2 * (V k j * Y true k + V k j * Y false k)) := by
      refine mul_le_mul_of_nonneg_left (pth_total_mono _ _ _ _ ?_) hτ
      intro k hk j hj _ hf
      have h' := (arr_step_bound F L Z χ Bs hE hχ hK hN ht hh hh₁ hd hdh hed hr hδ hlog hM
        h hcov b b k hk hf j hj).2
      refine (mul_le_mul_of_nonneg_left h' (hV k j)).trans_eq ?_
      rw [Fintype.sum_bool]
      unfold Y
      ring
    _ ≤ _ := by
      rw [pth_total_mul, pth_total_add]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (hi true) (hi false)) (by norm_num : (0:ℝ) ≤ 2)) hτ).trans_eq ?_
      unfold B
      ring

end ChaosF.Proofs
