module

public import ChaosF.Section7.Proofs.PthShortPair
public import ChaosF.Section7.Proofs.ArrStepDev
public import ChaosF.Section7.Proofs.PthShortBall
public import ChaosF.Section7.Proofs.PthShortDyadic
public import ChaosF.Section7.Proofs.PthPropSymm

/-! # Estimating the sum of the omitted forces at a fixed step time -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}
variable {C : Finset Pos}

theorem pth_short_point (Bs : ℕ → ℝ) (hE : F.E.Good pad Cf cf) (hχ : RadialCutoff χ)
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
    (W : Fin N → Fin N → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (Q : Fin N → Fin N → Prop) (hQ : ∀ i j, Q i j → pth_short_far L Z C i)
    (b : Bool) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, pth_total S Q (fun i j => W i j * pth_short_g L Z b i x) ≤ B)
    (a : Bool) (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
    (∑ k ∈ Sᶜ, pth_total S Q (fun i j => W i j * (charge N * pth_short_diff F L Z a i k u))) ≤
      (64 * charge N * B) * ((2 + |Cf|) * L.I.h * (Λ₁ * L.I.P)) := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (arr_step_dev F L Z χ hE ht hh hh₁ h a u hu) (by positivity : 0 ≤ 64 * charge N * B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  let x := (Z u k).1
  let y := (L.I.ref F.E Z a u k).1
  let A := charge N * (32 * (L.I.h + ‖x - y‖))
  let g := fun v i j => W i j * pth_short_g L Z b i v
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ pth_total S Q (fun i j => A * (g x i j + g y i j)) := by
      apply pth_total_mono
      intro i hi j _ _ hv
      have H := (pth_short_pair F L Z χ Bs hE hχ hK hN ht hh hh₁ hd hdh hed hr
        hδ hlog hM h hcov b a i hi (hQ i j hv) k hk u hu).2.2.2
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hq) (hw i j)).trans_eq ?_
      unfold A g x y
      ring
    _ = A * (pth_total S Q (g x) + pth_total S Q (g y)) := by
      rw [pth_total_mul, pth_total_add]
    _ ≤ A * (B+B) := mul_le_mul_of_nonneg_left (add_le_add (hb x) (hb y)) ha
    _ = _ := by unfold A x y; ring

noncomputable def pth_short_B (Λ₁ z : ℝ) :=
  72 * logScale N * Λ₁ * (charge N / z^2 / L.I.h^3 + 2 * N * scTau N / L.I.h)

theorem pth_short_column (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hr : scRf N ≤ L.I.h)
    (hΛ : 0 ≤ Λ₁) (hτ : 0 < scTau N) (hτ₁ : scTau N ≤ 1)
    (b : Bool) (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (Q : Fin N → Fin N → Prop) (x : Pos) :
    pth_total S Q (fun i j => pth_W F L Z U κ b z i j * pth_short_g L Z b i x) ≤
      pth_short_B L Λ₁ z := by
  let W := pth_W F L Z U κ b z
  have hw (i j) : 0 ≤ W i j := by unfold W pth_W Ww charge; split <;> positivity
  refine (pth_total_restrict S Q (fun _ _ => True) _ (fun _ _ _ => trivial) ?_).trans
    (pth_short_dyadic hN S W hw (fun i => ‖(Z (L.I.from' b) i).1 - x‖) L.I.h
      (charge N / z^2) (2 * N * scTau N) Λ₁ hh hh₁ hr (by unfold charge; positivity)
      (by positivity) hΛ ?_)
  · intro i _ j _ _ _
    exact mul_nonneg (hw i j) (inv_nonneg.mpr (pow_nonneg (hh.le.trans (le_max_left _ _)) _))
  · exact fun r h' => pth_short_ball F L b _ _ κ Λ₁ S P Bs T pad Cf cf (hF b) (h.tests b).tubes
      (h.tests b).visits hΛ hτ hτ₁ x r (hr.trans h'.1) h'.2 z hz

end ChaosF.Proofs
