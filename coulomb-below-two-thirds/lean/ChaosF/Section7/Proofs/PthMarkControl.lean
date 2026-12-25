module

public import ChaosF.Section4.Proofs.PointwiseSumAssembly
public import ChaosF.Section7.Proofs.PthMarkRow
public import ChaosF.Section7.Proofs.PthMarkScalar
public import ChaosF.Section7.Proofs.PthRefForce
public import ChaosF.Section7.Proofs.PthRefVelocity

/-! # Isolated outer labels have a uniform velocity bound -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

theorem pth_mark_control
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hc : (N : ℝ)^(-c₀) ≤ 1/8) (b : Bool) (i : Fin N) (hi : i ∈ S)
    (hdw : ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j))
    (hdSc : L.I.d ≤ scD N) (hs : ¬ SlowAt F L b (Z (L.I.from' b)) S₀ i)
    (hΛ : 0 ≤ Λ₀) (hD : scD N ≤ L.I.h)
    (hsep : ∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b,
      L.I.h ≤ ‖(Z u i).1 - (Z u k).1‖ ∧ ∀ back,
      L.I.h ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u k).1‖)
    (hh₁ : L.I.h ≤ 1) (houter : L.Outer) (Cl x : ℝ) (hx : 1 ≤ x) (he : Λ₀ = Cl * x) :
    let X := Z (L.I.from' b)
    dvv F L Z i ≤ 200 * (1 + Real.exp (max 1 Cf)) * (|Cl|+1)^2 * x^2 *
      (L.I.h * (scD N + pPlus L.I.h N * charge N / L.I.h ^ 2 +
        charge N / (L.I.h * L.I.d * scum N)) + ∑ j ∈ S₀.erase i, bn F L b X S₀ i j) := by
  intro X
  let B := ∑ j ∈ S₀.erase i, bn F L b X S₀ i j
  let D := L.I.h * scD N
  let m := charge N / (L.I.d * scum N)
  let p := L.I.h * (pPlus L.I.h N * charge N / L.I.h^2)
  have hv (t) (ht' : t ∈ Icc L.I.a L.I.b) :
      ‖(Z t i).2 - (L.I.ref F.E Z b t i).2‖ ≤
        Λ₀*D + (192*B + 192*(D+m)*Λ₀ + 4*Λ₀^2*p) := by
    refine (pth_ref_force_radius F L Z χ (scD N) hE hN ht hh h.sol hχ b i t ht').trans ?_
    rw [add_assoc]
    refine add_le_add ?_ (pth_mark_row F L Z χ hE hN ht hh hχ h hd hed hdD hc b i hi hdw
      hdSc hs hΛ hD hsep)
    refine csSup_le ⟨_, t, ht', rfl⟩ ?_
    rintro _ ⟨v,hv,rfl⟩
    exact h.far houter b i ((h.tests b).sub hi) v hv hsep
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hum : 0 < scum N := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _)
  have hD₀ := hd.trans_le hdSc
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro j _
    unfold bn
    split
    · exact (pointwise_price_positive L.I F.E ht hh hε hN b (X i) (X j)).2.2
    · exact le_rfl
  have hplus : 0 ≤ pPlus L.I.h N := by
    unfold pPlus muPlus ChaosF.hc scD scW powScale likelihoodScale
    positivity
  have ht' := pth_ref_velocity F L Z pad Cf cf hE h.sol ht hh hh₁ b i _ hv
  rw [he] at ht'
  refine (ht'.trans (pth_mark_scalar Cl _ x D p m B (by positivity) hx
    (mul_nonneg hh.le hD₀.le) (by unfold p; positivity) (by unfold m; positivity) hB)).trans_eq ?_
  congr 2
  unfold D p m
  rw [mul_add L.I.h, mul_add L.I.h]
  have hm : L.I.h * (charge N / (L.I.h * L.I.d * scum N)) = charge N / (L.I.d * scum N) := by
    field_simp
  rw [hm]

end ChaosF.Proofs
