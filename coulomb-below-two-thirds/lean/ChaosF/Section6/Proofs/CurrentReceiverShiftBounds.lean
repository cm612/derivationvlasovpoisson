module
public import ChaosF.Section6.Proofs.CurrentSignedPairCap
public import ChaosF.Section6.Proofs.CurrentSignedLinearCap
public import ChaosF.Section6.Proofs.CurrentSignedSetupScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped NNReal

noncomputable def currentSupShift {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (Zh : Config N)
    (i j : Fin N) : ℝ :=
  sSup ((fun t=>‖Tcur F L χ Zh i j t‖) '' Icc L.I.a L.I.b)

theorem current_rCur_eq {N : ℕ} (L : Restart N) (hI : L.InnerL) : rCur L=curSigR N := by
  unfold rCur curSigR dPlus
  rw [hI.1]

/-- Extract the pair-specific supremum from the frozen derivative
certificate. The weighted first moment keeps this smaller pair
price, while the pointwise Bernstein cap uses its common upper bound. -/
theorem current_receiver_shift_bounds {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hI : L.InnerL)
    (C : ℝ) (hC : 0≤C) (m : ℕ)
    (h₁ : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤C*logScale N^m*dCur L)
    (h₂ : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh j i t‖+L.I.h*‖deriv (Tcur F L χ Zh j i) t‖≤C*logScale N^m*dCur L) :
    let D := 2*C*logScale N^m*dCur L
    let Δ := currentSupShift (F:=F) L χ Zh i j+currentSupShift (F:=F) L χ Zh j i
    0≤Δ ∧ Δ≤D ∧
    (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖≤Δ ∧ ‖Tcur F L χ Zh j i t‖≤Δ ∧
      ‖Tcur F L χ Zh i j t-Tcur F L χ Zh j i t‖≤Δ ∧
      ‖deriv (Tcur F L χ Zh i j) t-deriv (Tcur F L χ Zh j i) t‖≤D/L.I.h) := by
  intro D Δ
  have hh : 0<L.I.h := by rw [hI.1]; unfold scH powScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have ha : 0≤L.I.a := hF.ok.start.trans hL.start
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  let I := Icc L.I.a L.I.b
  have hIne : I.Nonempty := ⟨L.I.a,le_rfl,hL.order⟩
  have hsup (a b : Fin N)
      (h : ∀ t∈I,‖Tcur F L χ Zh a b t‖+L.I.h*‖deriv (Tcur F L χ Zh a b) t‖≤C*logScale N^m*dCur L) :
      0≤currentSupShift (F:=F) L χ Zh a b ∧
      currentSupShift (F:=F) L χ Zh a b≤C*logScale N^m*dCur L ∧
      ∀ t∈I,‖Tcur F L χ Zh a b t‖≤currentSupShift (F:=F) L χ Zh a b := by
    let S := (fun t=>‖Tcur F L χ Zh a b t‖) '' I
    have hSne : S.Nonempty := hIne.image _
    have hbdd : BddAbove S := by
      refine ⟨C*logScale N^m*dCur L,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact (le_add_of_nonneg_right (mul_nonneg hh.le (norm_nonneg _))).trans (h t ht)
    have hle : ∀ t∈I,‖Tcur F L χ Zh a b t‖≤sSup S := fun t ht=> le_csSup hbdd ⟨t,ht,rfl⟩
    refine ⟨(norm_nonneg _).trans (hle L.I.a ⟨le_rfl,hL.order⟩),csSup_le hSne ?_,hle⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (le_add_of_nonneg_right (mul_nonneg hh.le (norm_nonneg _))).trans (h t ht)
  obtain ⟨h₁a,h₁b,h₁c⟩ := hsup i j h₁
  obtain ⟨h₂a,h₂b,h₂c⟩ := hsup j i h₂
  refine ⟨add_nonneg h₁a h₂a,(add_le_add h₁b h₂b).trans_eq (by unfold D; ring),?_⟩
  intro t ht
  refine ⟨(h₁c t ht).trans (le_add_of_nonneg_right h₂a),(h₂c t ht).trans (le_add_of_nonneg_left h₁a),
    (norm_sub_le _ _).trans (add_le_add (h₁c t ht) (h₂c t ht)),?_⟩
  apply (le_div_iff₀ hh).mpr
  have hd := mul_le_mul_of_nonneg_right (norm_sub_le (deriv (Tcur F L χ Zh i j) t) (deriv (Tcur F L χ Zh j i) t)) hh.le
  unfold D
  nlinarith only [h₁ t ht,h₂ t ht,hd,norm_nonneg (Tcur F L χ Zh i j t),norm_nonneg (Tcur F L χ Zh j i t)]
end ChaosF.Proofs
