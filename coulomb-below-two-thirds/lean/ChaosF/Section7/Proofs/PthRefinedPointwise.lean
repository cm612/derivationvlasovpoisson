module

public import ChaosF.Section7.Proofs.PthRefControl
public import ChaosF.Section4.Proofs.RatioDwell
public import ChaosF.Section4.Proofs.RatioSupport
public import ChaosF.Section3.Proofs.SparseCells

/-! # Refined displacement for a prescribed array (L7621–7656) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_refined_strong (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (_hP : P.Ok) (hχ : RadialCutoff χ) : AlongList P Bs T pad Cf cf χ fun {N} F L Z _ Λ₂ S₀ S =>
    ∀ back, let Zs := Z (L.I.from' back); DevBound F L back Zs Λ₂ S₀ (fun r => if r ∈ S₀ then dvv F L Z r else 0) ∧
      ∀ i ∈ S, ∀ e : ℝ, 0 ≤ e → dvv F L Z i ≤ Λ₂ * (extA F L χ back Zs i + e + matT F L back Zs L.I.d S₀ (dvv F L Z) i + ∑ l ∈ S₀.erase i, bn F L back Zs S₀ i l +
        ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i) := by
  intro c₀ Cl ml m₁ hc₀
  by_cases hCf : 0 < Cf
  swap
  · refine ⟨1,one_pos,0,2,?_⟩
    intro F N L Z U S₀ S κ c Λ Λ₁ _ _ hF
    exact (hCf (hF false).env.data.C_pos).elim
  obtain ⟨n₀,hsmall⟩ := cap_small_power c₀ (1/8) hc₀ (by norm_num)
  obtain ⟨n₁,hcore⟩ := miss_core_small
  obtain ⟨n₂,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  let G := 1 + Real.exp (max 1 Cf)
  let A := max (G * 192) (max (4*Cl) (G*Cl))
  have hG : 0 < G := by unfold G; positivity
  have hA : 0 < A := (show 0 < G*192 by positivity).trans_le (le_max_left _ _)
  refine ⟨A,hA,ml,n₀+n₁+n₂,?_⟩
  intro F N L Z U S₀ S κ c Λ Λ₁ _ hN hF h b
  have hn := (hF b).two
  have hE := (hF b).env
  have ht : L.I.InTime F.E.T :=
    ⟨(hF b).ok.start.trans h.ok.start,h.ok.order,
      h.ok.suffix.trans (h.ok.stop.trans (hF b).ok.stop),h.ok.len⟩
  have hs : L.I.Scales := by
    rcases h.ok.level with hl|hl
    · exact .inr (.inl ⟨hl.1,hl.2.1⟩)
    · exact .inl ⟨hl.1,hl.2.1⟩
  obtain ⟨hh,hh₁,hd,_⟩ := miss_step_scales L.I hn hs
  have hdD := ratio_d_le_near L.I hn hs
  have hed : F.E.ε N ≤ L.I.d / 4 :=
    (hcore N (by omega) hn F.E.β hE.beta L.I hs).trans (by linarith)
  have hp := one_le_pow₀ (st_logScale_one hn) (n := ml)
  have hl : 0 ≤ Cl * logScale N ^ ml := by
    obtain ⟨s,_,hcost⟩ := h.list.square b
    exact nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hcost) hh
  constructor
  · refine pth_ref_dev_bound F L Z pad Cf cf hE h.sol ht hh hh₁ hn hdD h.list hl b _ ?_ ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (zero_le_one.trans hp)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (zero_le_one.trans hp)
  · intro i hi e he
    refine pth_ref_control F L Z χ hE hn ht hh hχ h hd hed hdD (hsmall N (by omega)) b i hi
      ?_ hh₁ _ ((le_max_left _ _).trans (le_mul_of_one_le_right hA.le hp)) e he
    intro j hj
    have hp' := h.list.prices b
    exact (hdwell N (by omega) hn L.I hs F.E hE ht b _ _
      (hp'.speed i ((h.tests b).sub hi)) (hp'.speed j hj)).1

theorem pth_refined_pointwise (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongList P Bs T pad Cf cf χ fun {N} F L Z _ Λ₂ S₀ S =>
    ∀ back, let Zs := Z (L.I.from' back); DevBound F L back Zs Λ₂ S₀ (fun r => if r ∈ S₀ then dvv F L Z r else 0) ∧
      ∀ i ∈ S, dvv F L Z i ≤ Λ₂ * (extA F L χ back Zs i + L.sq + matT F L back Zs L.I.d S₀ (dvv F L Z) i + ∑ l ∈ S₀.erase i, bn F L back Zs S₀ i l +
        ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i) := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨A,hA,m,N₀,ha⟩ := pth_refined_strong P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨A,hA,m,N₀,?_⟩
  intro F N L Z U S₀ S κ c Λ Λ₁ hc hN hF h b
  have hb := ha F N L Z U S₀ S κ c Λ Λ₁ hc hN hF h b
  exact ⟨hb.1, fun i hi => hb.2 i hi L.sq (Real.sqrt_nonneg _)⟩

end ChaosF.Proofs
