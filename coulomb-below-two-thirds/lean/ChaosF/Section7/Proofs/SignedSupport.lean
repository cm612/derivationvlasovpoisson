module

public import ChaosF.Section7.Proofs.SignedEvents
public import ChaosF.Section7.Proofs.SignedGeometry

@[expose] public section

namespace ChaosF.S7

open S6 Set

abbrev SignedDerivInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A Cl : ℝ) (ml : ℕ) : Prop :=
  ∀ (C : ℝ) (m : ℕ), ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ,
    ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N →
    SignedOuter P F L (Cl * logScale N ^ ml) → ∀ (Zh : Config N) (S : Finset (Fin N)),
    F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ ξ₀ : Fin N → Pos, (∀ l, ‖ξ₀ l‖ ≤ 1) →
      0 < F.mult L.I.a (shift Zh ξ₀) i j → ∀ ξ : Fin N → Pos, (∀ l, ‖ξ l‖ ≤ 1) →
      ∀ t ∈ Icc L.I.b L.T',
        dprime F L χ Zh i j ≤ C' * (gz (-2) N * (scTau N * T0 L)) ∧
        (∀ k ≤ 2, ‖iteratedFDeriv ℝ k
          (fun x : Pos => Qhat F L χ Zh (shift Zh (Function.update ξ j x)) i j t) (ξ j)‖ ≤
            C' * (dprime F L χ Zh i j + dprime F L χ Zh j i)) ∧
        scTau N * ‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖ ≤
          C' * (dprime F L χ Zh i j + dprime F L χ Zh j i)

private theorem signed_support_scales (Cf K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (L : Restart N) (β : ℝ), L.Outer → BetaRange β →
      Cf*scTau N^2 ≤ 1/4 ∧ 4*(scRf N/scTau N) ≤ scBf N/2 ∧
      coreRadius β N ≤ scRho N ∧ scRho N ≤ scRf N ∧
      K*(gz (-2) N*(scTau N*T0 L)) ≤ scRf N := by
  obtain ⟨N₁,h₁⟩ := RepulsiveChaos.rpow_threshold_nat 0.200388 (4*Cf) (by norm_num)
  obtain ⟨N₂,h₂⟩ := RepulsiveChaos.rpow_threshold_nat 0.311725 8 (by norm_num)
  obtain ⟨N₃,h₃⟩ := RepulsiveChaos.rpow_threshold_nat 0.09924754 K (by norm_num)
  refine ⟨max 2 (max (max N₁ N₂) N₃),?_⟩
  intro N hN L β hL hβ
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast (show 1 ≤ N by omega)
  have hx0 : 0 < x := by linarith
  have hτ : scTau N = x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hb : scBf N = x^(-0.09:ℝ) := by norm_num [scBf,powScale,eta,x]
  have hρ : scRho N = x^(-0.565751:ℝ) := by norm_num [scRho,powScale,eta,x]
  have hT : T0 L = x^(-0.5009725:ℝ) := by
    have hq : charge N = x^(-1:ℝ) := by simp [charge,x,Real.rpow_neg_one]
    have hh : L.I.h = x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
    have hG : scGam N = x^(0.108819:ℝ) := by norm_num [scGam,powScale,eta,x]
    rw [T0,hG,Restart.sq,hq,hh,←Real.rpow_add hx0,Real.sqrt_eq_rpow,←Real.rpow_mul hx0.le,
      ←Real.rpow_add hx0]
    norm_num
  have hf : gz (-2) N = x^(-0.00000004:ℝ) := by norm_num [gz,eta,x]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hτ,←Real.rpow_mul_natCast hx0.le]
    have hh := mul_le_mul_of_nonneg_right (h₁ N (by omega))
      (show 0 ≤ x^(-0.200388:ℝ) by positivity)
    change 4*Cf*x^(-0.200388:ℝ) ≤ x^(0.200388:ℝ)*x^(-0.200388:ℝ) at hh
    rw [←Real.rpow_add hx0,show (0.200388:ℝ) + -0.200388 = 0 by norm_num,Real.rpow_zero] at hh
    norm_num
    linarith
  · rw [hR,hτ,hb,←Real.rpow_sub hx0]
    have hh := mul_le_mul_of_nonneg_right (h₂ N (by omega))
      (show 0 ≤ x^(-0.401725:ℝ) by positivity)
    change 8*x^(-0.401725:ℝ) ≤ x^(0.311725:ℝ)*x^(-0.401725:ℝ) at hh
    rw [←Real.rpow_add hx0] at hh
    norm_num at hh ⊢
    linarith
  · rw [hρ,coreRadius]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hβ.1])
  · rw [hR,hρ]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  · rw [hf,hτ,hT,hR,←Real.rpow_add hx0,←Real.rpow_add hx0]
    calc
      _ ≤ x^(0.09924754:ℝ)*x^(-0.60116654:ℝ) := by
        have hl : K ≤ x^(0.09924754:ℝ) := h₃ N (by omega)
        norm_num at hl ⊢
        exact mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by rw [←Real.rpow_add hx0]; norm_num

theorem signed_support_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A : ℝ) (hA : 20 ≤ A) (Cl : ℝ) (ml : ℕ)
    (hD : SignedDerivInput P Bs T pad Cf cf χ A Cl ml) :
    SignedSupportInput P Bs T pad Cf cf χ A Cl ml := by
  intro C m
  obtain ⟨K,hK,Nd,hd⟩ := hD C m
  obtain ⟨Ns,hs⟩ := signed_support_scales Cf (2*K^2) (by positivity)
  refine ⟨max 2 (max Nd Ns),?_⟩
  intro F N L hN hF hL Zh S hC ξ hξ i hi j hj hij hNot
  obtain ⟨hτ,hslow,hε,hρ,hK'⟩ := hs N (by omega) L F.E.β hL.2.1 hF.env.beta
  refine signed_noncandidate_zero F L hF.env hF.ok (hF.prof.symm ▸ hP) hL.1 hA (by omega)
    hτ hslow hρ hε χ Zh ξ hξ i j hij.ne hNot ?_
  intro hm t ht
  have hab := hd F N L (by omega) hF hL Zh S hC i hi j hj hij.ne ξ hξ hm ξ hξ t ht
  have hm' : 0 < F.mult L.I.a (shift Zh ξ) j i := by
    have hmEq : F.mult L.I.a (shift Zh ξ) j i = F.mult L.I.a (shift Zh ξ) i j := by
      unfold Pred.mult
      have hset : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
        ext k
        simp [and_comm]
      rw [hset]
      exact Finset.prod_congr rfl fun k _ => mul_comm _ _
    rwa [hmEq]
  have hba := hd F N L (by omega) hF hL Zh S hC j hj i hi hij.ne.symm ξ hξ hm' ξ hξ t ht
  have h0 := hab.2.1 0 (by omega)
  rw [norm_iteratedFDeriv_zero,Function.update_eq_self] at h0
  refine h0.trans ?_
  calc
    _ ≤ K*((K*(gz (-2) N * (scTau N * T0 L)))+(K*(gz (-2) N * (scTau N * T0 L)))) :=
      mul_le_mul_of_nonneg_left (add_le_add hab.1 hba.1) hK.le
    _ = (2*K^2)*(gz (-2) N * (scTau N * T0 L)) := by ring
    _ ≤ _ := hK'

end ChaosF.S7
