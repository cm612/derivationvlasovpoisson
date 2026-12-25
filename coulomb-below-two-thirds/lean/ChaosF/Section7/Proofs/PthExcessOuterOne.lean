module

public import ChaosF.Section7.Proofs.PthExcessScalar
public import ChaosF.Section7.Proofs.PthExcessIdentity
public import ChaosF.Section7.Proofs.PthExcessField
public import ChaosF.Section7.Proofs.PthExcessEdge

/-! # Marker displacement for one label after removing the direct edge -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} {U : Fin N → ℝ → Pos}

def pth_excess_clear (S₀ : Finset (Fin N)) (i : Fin N) :=
  ∀ l, l ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b,
    L.I.h ≤ ‖(Z u i).1 - (Z u l).1‖ ∧ ∀ back,
      L.I.h ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖

theorem pth_excess_outer_one (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hn : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh' : 0 < L.h') (hh₁ : L.I.h ≤ L.h')
    (hs : L.h' ≤ 1 / 20) (hcf : Cf * (4 * L.h') ≤ 1 / 16)
    (hsize : 5 + 2 * (logScale N ^ 2 + Cf) ≤ (N:ℝ))
    (hc : (N : ℝ)^(-c₀) ≤ 1/8)
    (ho : L.Outer) (hΛ : 0 ≤ Λ₀)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hdSc : L.I.d ≤ scD N) (hD : scD N ≤ L.I.h)
    (b : Bool)
    (hdw : ∀ r ∈ S, ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) j))
    (i k : Fin N) (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k)
    (t : ℝ) (ht' : t ∈ Icc F.α F.θ) (hem : L.Em t ≠ 0)
    (hclear : pth_excess_clear F L Z S₀ i)
    (hslow : ¬ SlowAt F L b (Z (L.I.from' b)) S₀ i) :
    let X := Z (L.I.from' b)
    let x u := (F.rel (L.I.from' b) X i k u).1
    ‖x t‖ ≤ 5 * scRf N → (∀ u ∈ Icc L.I.a L.I.b, scRf N ≤ ‖x u‖) →
    ‖(F.path (L.I.from' (!b)) (Z (L.I.from' (!b))) i t).1 - (F.path (L.I.from' b) X i t).1‖ ≤
      pth_excess_A N Cf Λ₀ * (L.h' * (pth_excess_floor L + pth_excess_rowCost F L b X S₀ i k) +
        scRf N * pth_excess_pair L X i k + L.h'^3 * dvv F L Z i) := by
  intro X x hx hsep
  have hE := (hF b).env
  have hf := h.far ho b i ((h.tests b).sub hi)
  have hs' (u) (hu : u ∈ Icc L.I.a L.I.b) : |t-u| ≤ 4 * L.h' := by
    have hn' := mt (h.ok.em_zero t) hem
    push Not at hn'
    exact abs_le.mpr ⟨by linarith [h.ok.len,hu.2], by linarith [h.ok.len,hu.1]⟩
  have h₁ := pth_excess_identity F L Z P Bs T pad Cf cf Λ₀ hn hF h.ok h.sol b i t ht'
  have h₂ := pth_excess_field F L Z P Bs T pad Cf cf Λ₀ hn hF h.ok h.sol b i t ht' hem hh₁ hh'
  have hD₀ := hd.le.trans hdSc
  have h₃ := pth_excess_force F L Z χ hE hn ht h.sol hχ b i k hik.symm hh₁ hh' t hs'
    (Λ₀ * (L.I.h * scD N)) (by positivity) (fun u hu => hf u hu hclear)
  have h₄ := pth_excess_edge_bound F L Z χ P Bs T pad Cf cf hn hF hχ h ht hh' hh₁ hs hcf
    hsize hc b i k hi hk hik t ht' hem hx hsep
  have h₅ := pth_excess_row F L Z χ hE hn ht hh hχ h hd hed hdD hc b i hi (hdw i hi)
    hdSc hslow hΛ hD hclear k ((h.tests b).sub hk)
  refine h₁.trans (le_trans (add_le_add (h₃.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₅ (by positivity))) h₄)) h₂) ?_)
  rw [pth_excess_floor, ite_eq_left ho]
  have hr : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp : 0 ≤ pPlus L.I.h N := by unfold pPlus muPlus ChaosF.hc likelihoodScale scD scW powScale; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hm : 0 ≤ scum N := by unfold scum scu0 powScale; positivity
  have hdv : 0 ≤ dvv F L Z i := Real.sSup_nonneg (fun _ ⟨_, _, hv⟩ => hv ▸ norm_nonneg _)
  exact pth_excess_scalar hn Cf Λ₀ hE.data.C_pos.le hΛ L.h' (scRf N) (L.I.h * scD N)
    (charge N / (L.I.d * scum N)) (L.I.h * (pPlus L.I.h N * charge N / L.I.h^2))
    (pth_excess_rowCost F L b X S₀ i k) (pth_excess_pair L X i k) (dvv F L Z i)
    hh'.le hr (by positivity) (by positivity) (by positivity)
    (pth_excess_rowCost_nonneg F L b X S₀ ht hh hn i k) (by unfold pth_excess_pair; positivity) hdv

end ChaosF.Proofs
