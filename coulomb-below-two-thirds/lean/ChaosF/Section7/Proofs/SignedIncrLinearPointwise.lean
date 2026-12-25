module

public import ChaosF.Section7.Proofs.SignedIncrLinearWorkCap
public import ChaosF.Section7.Proofs.SignedIncrOffsets
public import ChaosF.Section7.Proofs.SignedIncrAbsoluteScales
public import ChaosF.Section7.Proofs.SignedIncrSuffixScales
public import ChaosF.Section7.Proofs.SignedIncrDprime
public import ChaosF.Section7.Proofs.SignedIncrVelocityBound
public import ChaosF.Section7.OuterRestartDefs
public import ChaosF.Section7.Proofs.SignedWeights

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- A displacement-linear bound for the exact frozen offset increment.
The quantitative core field of the setup is used through the uniform
work cap; neither the constant nor the threshold depend on the profile. -/
theorem signed_incr_linear_pointwise_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0<C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C*logScale N^m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C*logScale N^m) Zh S M →
      ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)) (e : Fin n) (ω : Fin n → Pos × Pos),
      |Xinc F L χ Zh M ξ C₁ ω e| ≤ C'*(charge N/F.E.ε N^2)*dpair F L χ Zh M e := by
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,2,fun F N L _ h => (hCf h.env.data.C_pos).elim⟩
  let D := 1+Real.exp (max 1 Cf)
  let K := 216*max 0 (Bs 1)*D
  obtain ⟨Cw,hCw,hWork⟩ := signed_incr_linear_work_cap Bs Cf hCf.le
  let C' := Cw*(1+K)
  have hD : 0 ≤ D := by unfold D; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hC' : 0<C' := by unfold C'; positivity
  obtain ⟨N₁,hAs⟩ := signed_incr_absolute_scales
  obtain ⟨N₂,hCap⟩ := cap_scales Cf
  obtain ⟨N₃,hNe⟩ := nc_small_scales Cf
  obtain ⟨N₄,hSmall⟩ := signed_incr_suffix_scales (2*D) 0
  obtain ⟨N₅,hSize⟩ := signed_incr_suffix_scales (K*500000*C) m
  refine ⟨C',hC',max N₁ (max N₂ (max N₃ (max N₄ N₅))),?_⟩
  intro F N L hn h ho Zh S hS n M hM ξ A₁ e ω
  let η := freeze M A₁ e (glue M ξ ω)
  let Z := shift Zh η
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let U := Uhat F L χ Zh Z
  let Λ := C*logScale N^m
  have hη : ∀ k, ‖η k‖ ≤ 1 := signed_incr_frozen_unit M ξ A₁ ω e
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hΛ : 0 ≤ Λ := (Nat.cast_nonneg _).trans (hS.comp i (hM.mem e).1)
  obtain ⟨_,hΓ,hf,hy,hu,_,_⟩ := hAs N (by omega) h.two
  obtain ⟨hε,_,hR,hτ,_,hρ,hrho,hs,_⟩ := hCap N (by omega) F.E.β h.env.beta
  obtain ⟨hexp,hspace⟩ := hNe N (by omega)
  have hSmall' : 2*D*scTau N*T0 L ≤ scRf N := by
    have hh := (hSmall N (by omega) L ho.2.1).1
    simp only [pow_zero,mul_one] at hh
    change 2*D*scTau N*T0 L ≤ _
    rw [mul_assoc (2*D)]
    exact hh.trans (by linarith)
  have hgz : 0<gz 2 N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := h.two; omega)) _
  have hgz₁ : 1 ≤ gz 2 N := by linarith [(div_le_iff₀ hgz).mp hΓ]
  have hT : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  let J := Icc L.I.b L.T'
  let Y := fun t => (F.dz s Z i j t).1
  let q := Qhat F L χ Zh Z i j
  let V := K*dpair F L χ Zh M e
  have hdp : 0 ≤ dpair F L χ Zh M e := signed_dpair_nonneg F L χ Zh M e
  have hV : 0 ≤ V := mul_nonneg hK hdp
  have hq : 0 ≤ charge N := by unfold charge; positivity
  change |incr F L χ Zh Z i j| ≤ _
  by_cases hm₀ : F.mult s Z i j=0
  · unfold incr
    rw [hm₀,zero_mul,zero_mul,abs_zero]
    positivity
  have hm := hm₀
  have hpos : 0<F.mult s Z i j :=
    lt_of_le_of_ne (cap_mult_unit s Z hpF i j).1 (Ne.symm hm)
  have hpos' : 0<F.mult s Z j i := by rwa [cap_mult_symm]
  have hd₁ := signed_incr_dprime_bound L χ P Bs T pad Cf cf A Λ h hpF ho.1
    Zh η hη hexp hR hτ hf hy hu S hS i j (hM.mem e).1 hpos
  have hd₂ := signed_incr_dprime_bound L χ P Bs T pad Cf cf A Λ h hpF ho.1
    Zh η hη hexp hR hτ hf hy hu S hS j i (hM.mem e).2 hpos'
  have hsum : K*(dprime F L χ Zh i j+dprime F L χ Zh j i) ≤ (K*500000*C)*logScale N^m*(scTau N*T0 L) := by
    have hδ : 500000/gz 2 N ≤ 500000 := div_le_self (by norm_num) hgz₁
    calc
      _ ≤ K*((500000/gz 2 N*Λ)*(scTau N*T0 L)) :=
        mul_le_mul_of_nonneg_left ((add_le_add hd₁ hd₂).trans_eq (by ring)) hK
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hδ hΛ) (mul_nonneg hτ.le hT)) hK).trans_eq
        (by unfold Λ; ring)
  have hs₁ := (hSize N (by omega) L ho.2.1).1
  have hs₂ := (hSize N (by omega) L ho.2.1).2.1
  have hVR : V ≤ scRf N := hsum.trans (hs₁.trans (by linarith))
  have hg (t : ℝ) (ht : t ∈ J) : ‖q t‖ ≤ V ∧
      ‖signedIncrShiftVel (F:=F) L U Z i j t‖+‖signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ scBf N/4 := by
    obtain ⟨hQ₁,hQ₂,_⟩ := signed_incr_Q_row_bound L χ P Bs T pad Cf cf h hpF ho.1 ho.2.1
      Zh η η hη hη hexp hΓ hSmall' i j hpos t ht
    obtain ⟨hV₁,hV₂,_⟩ := signed_incr_Q_velocity_bound L χ P Bs T pad Cf cf h hpF ho.1 ho.2.1
      Zh η η hη hη hexp hΓ hSmall' i j hpos t ht
    refine ⟨?_,?_⟩
    · change ‖shiftQ F L U Z i j t-shiftQ F L U Z j i t‖ ≤ V
      exact (norm_sub_le _ _).trans ((add_le_add hQ₁ hQ₂).trans_eq (by unfold V dpair K D i j; ring))
    · apply le_of_mul_le_mul_left ?_ hτ
      calc
        _ = scTau N*‖signedIncrShiftVel (F:=F) L U Z i j t‖+
            scTau N*‖signedIncrShiftVel (F:=F) L U Z j i t‖ := by ring
        _ ≤ K*(dprime F L χ Zh i j+dprime F L χ Zh j i) :=
          (add_le_add hV₁ hV₂).trans_eq (by unfold K D; ring)
        _ ≤ scTau N*((K*500000*C)*logScale N^m*T0 L) := hsum.trans_eq (by ring)
        _ ≤ scTau N*(scBf N/4) :=
          mul_le_mul_of_nonneg_left (hs₂.trans (by
            have hh : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg N) _
            linarith)) hτ.le
  have hh := hWork L χ Zh Z P T pad cf h hpF ho.1 i j hε hρ hrho hs (by linarith) V hV hVR
    (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2)
  let w := F.mult s Z i j*F.mark s Z L.Em i j
  have hw : w ∈ Icc (0:ℝ) 1 := signed_incr_weight_unit L Z ho.1 hpF i j
  change |w*(F.workAt s Z (fun t => Y t+q t) J i j-F.workAt s Z Y J i j)| ≤ _
  rw [abs_mul,abs_of_nonneg hw.1]
  refine ((mul_le_of_le_one_left (abs_nonneg _) hw.2).trans hh).trans ?_
  have hcoef : Cw*K ≤ C' := by unfold C'; nlinarith
  calc
    _ = (Cw*K)*(charge N/F.E.ε N^2)*dpair F L χ Zh M e := by unfold V; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) hdp

end ChaosF.S7
