module
public import ChaosF.Section7.Proofs.SignedNearScales
public import ChaosF.Section6.Proofs.PairCapScales

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- All numerical outer hypotheses for the signed-list placement tests,
uniformly over the permitted physical cutoff exponents. -/
theorem signed_outer_geometry (pad Cf u₀ : ℝ) (hpad : 0 < pad) (hCf : 0 ≤ Cf) (hu : 0 < u₀) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ (L : Restart N), L.Outer →
      ∀ (F : Pred), BetaRange F.E.β →
      16 ≤ N ∧ Cf ≤ (N:ℝ) ∧ 0 < F.E.ε N ∧ F.E.ε N ≤ rr L/16 ∧
      scTau N ≤ pad/2 ∧ Cf*scTau N^2 ≤ 1/8 ∧
      2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4 ∧ Cf*L.I.h^2 ≤ 1/24 ∧
      L.I.h ≤ u₀ ∧ L.I.h ≤ 1 ∧ L.I.h ≤ pad/2 := by
  let d := min (1/16:ℝ) (min (pad/2) (min u₀ (1/(24*(Cf+1)))))
  have hd : 0 < d := by
    unfold d
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min hu (by positivity)))
  obtain ⟨N₁,hN₁⟩ := cap_small_power (0.1:ℝ) d (by norm_num) hd
  refine ⟨max 16 (max ⌈Cf⌉₊ N₁),?_⟩
  intro N hN L hOuter F hβ
  simp only [max_le_iff] at hN
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ)≤(N:ℝ); exact_mod_cast (show 1 ≤ N by omega)
  have hx₀ : 0 < x := by linarith
  have hh : L.I.h=x^(-0.219583:ℝ) := by rw [hOuter.1]; norm_num [sch1,powScale,eta,x]
  have hτ : scTau N=x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hlam : scLam N=x^(0.108759:ℝ) := by norm_num [scLam,powScale,eta,x]
  have hr : rr L=x^(-0.4989675:ℝ) := by
    unfold rr dPlus
    rw [hlam,hh]
    change (x*x^(-0.219583:ℝ))^(-(1/2:ℝ))/x^(0.108759:ℝ) = _
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx₀,←Real.rpow_mul hx₀.le,←Real.rpow_sub hx₀]
    norm_num
  have hτd : scTau N ≤ d := by
    rw [hτ]
    exact (Real.rpow_le_rpow_of_exponent_le hx (show (-0.100194:ℝ) ≤ -0.1 by norm_num)).trans
      (hN₁ N hN.2.2)
  have hhd : L.I.h ≤ d := by
    rw [hh]
    exact (Real.rpow_le_rpow_of_exponent_le hx (show (-0.219583:ℝ) ≤ -0.1 by norm_num)).trans
      (hN₁ N hN.2.2)
  have hτ₀ : 0 ≤ scTau N := by rw [hτ]; positivity
  have hh₀ : 0 ≤ L.I.h := by rw [hh]; positivity
  have h16 : d ≤ (1/16:ℝ) := min_le_left _ _
  have hpad' : d ≤ pad/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hu' : d ≤ u₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC' : d ≤ 1/(24*(Cf+1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ₁ : scTau N ≤ 1 := (hτd.trans h16).trans (by norm_num)
  have hh₁ : L.I.h ≤ 1 := (hhd.trans h16).trans (by norm_num)
  have hbτ : Cf*scTau N ≤ 1/24 := by
    have h1 := (le_div_iff₀ (show 0 < 24*(Cf+1) by positivity)).mp (hτd.trans hC')
    nlinarith
  have hbh : Cf*L.I.h ≤ 1/24 := by
    have h1 := (le_div_iff₀ (show 0 < 24*(Cf+1) by positivity)).mp (hhd.trans hC')
    nlinarith
  have hY : scYv N ≤ scUv N :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num [eta])
  have hU : 0 ≤ scUv N := by unfold scUv powScale; positivity
  have he : 0 < F.E.ε N := Real.rpow_pos_of_pos hx₀ _
  refine ⟨hN.1,(Nat.le_ceil Cf).trans (by exact_mod_cast hN.2.1),he,?_,hτd.trans hpad',?_,?_,?_,
    hhd.trans hu',hh₁,hhd.trans hpad'⟩
  · have hβ₀ := hβ.1
    rw [hr,Env.ε,coreRadius]
    have hR : 0 < x^(-0.4989675:ℝ) := Real.rpow_pos_of_pos hx₀ _
    have he : x^(-F.E.β)/x^(-0.4989675:ℝ) ≤ 1/16 := by
      rw [←Real.rpow_sub hx₀]
      exact (Real.rpow_le_rpow_of_exponent_le hx (show -F.E.β-(-0.4989675:ℝ)≤ -0.1 by linarith)).trans
        ((hN₁ N hN.2.2).trans h16)
    have hm := (div_le_iff₀ hR).mp he
    linarith
  · calc
      _ = (Cf*scTau N)*scTau N := by ring
      _ ≤ (1/24:ℝ)*1 := mul_le_mul hbτ hτ₁ hτ₀ (by norm_num)
      _ ≤ _ := by norm_num
  · calc
      _ = (8*(Cf*scTau N))*scYv N := by ring
      _ ≤ (8*(Cf*scTau N))*scUv N := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ 1*scUv N := mul_le_mul_of_nonneg_right (by linarith) hU
      _ = _ := by ring
  · calc
      _ = (Cf*L.I.h)*L.I.h := by ring
      _ ≤ (1/24:ℝ)*1 := mul_le_mul hbh hh₁ hh₀ (by norm_num)
      _ = _ := by ring

end ChaosF.S7
