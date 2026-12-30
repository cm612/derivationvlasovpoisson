module

public import RieszChaos.ProofsB.InfoGram.OscillatoryInformation
public import RieszChaos.Information.FixedDefs

/-! # A fixed inverse-frequency window gives an arbitrarily large information coefficient -/

@[expose] public section
namespace RieszChaos.ProofsB

theorem fixed_finite_oscillatory_clock {τ₀ K δ θ ε c : ℝ}
    (hτ₀ : 0 < τ₀) (hK : 0 < K) (hδ : 0 < δ) (hθ : 0 < θ)
    (hε : 0 < ε) (hc : 0 < c) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₀ ∧
      ∀ G : ℝ, ∃ L : ℝ, 1 ≤ L ∧ 8*Real.pi ≤ L*(2*ε) ∧
        ∀ t ∈ fixedMidTimeInterval (τ/L),
          0 < t ∧ t ≤ 1 ∧ 2*(δ+K)*t ≤ θ ∧
          2*(K*(L⁻¹+τ))+2*L*(K+δ)*t ≤ θ ∧
          2*(1+K*(L⁻¹+τ))*K*t^2 ≤ 1/64 ∧ G ≤ c*L^2*t := by
  let B : ℝ := 1+K+δ
  have hB : 0 < B := by dsimp [B]; positivity
  let τ := min τ₀ (min 1 (min (θ/(16*B)) (1/(256*B^2))))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htθ : τ ≤ θ/(16*B) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have htK : τ ≤ 1/(256*B^2) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨τ,hτ,min_le_left _ _,?_⟩
  intro G
  let L := max 1 (max (8*Real.pi/(2*ε)) (max τ⁻¹ (2*G/(c*τ))))
  have hL : 1 ≤ L := le_max_left _ _
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hL₁ : τ⁻¹ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL₂ : L⁻¹ ≤ τ := by
    rw [inv_le_comm₀ hLp hτ]
    exact hL₁
  have hL₃ : 2*G/(c*τ) ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L,hL,(div_le_iff₀ (by positivity)).mp ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro t ht
  change τ/L/2≤t ∧ t≤τ/L at ht
  have ht₀ : 0<t := (half_pos (div_pos hτ hLp)).trans_le ht.1
  have htL : L*t ≤ τ := by have hh := (le_div_iff₀ hLp).mp ht.2; linarith
  have htl : τ ≤ 2*(L*t) := by
    have hh := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp ht.1
    have h := (div_le_iff₀ hLp).mp hh
    linarith
  have hts : t≤τ := ht.2.trans (div_le_self hτ.le hL)
  have Hθ := (le_div_iff₀ (by positivity : 0<16*B)).mp htθ
  have HK := (le_div_iff₀ (by positivity : 0<256*B^2)).mp htK
  have hbK : K≤B := by dsimp [B]; linarith
  have hbD : δ+K≤B := by dsimp [B]; linarith
  refine ⟨ht₀,hts.trans hτ₁,?_,?_,?_,?_⟩
  · nlinarith [mul_le_mul (show δ+K≤B from hbD) hts ht₀.le hB.le]
  · have h₁ := mul_le_mul_of_nonneg_left hL₂ hK.le
    have h₂ := mul_le_mul_of_nonneg_right htL (show 0≤K+δ by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hbK hτ.le,mul_le_mul_of_nonneg_right hbD hτ.le]
  · have hSmall : K*(L⁻¹+τ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_right hL₂ τ) hK.le
      have hb₁ : 1≤B := by dsimp [B]; linarith
      have H := mul_le_mul_of_nonneg_right hbK hτ.le
      have H' := mul_le_mul_of_nonneg_left hb₁ (mul_nonneg hB.le hτ.le)
      nlinarith
    have hBound : (1+K*(L⁻¹+τ))*K*t^2 ≤ 2*B*τ := by
      have ht₂ : t^2 ≤ τ := by
        have h := mul_le_mul_of_nonneg_left (hts.trans hτ₁) ht₀.le
        nlinarith
      exact mul_le_mul (mul_le_mul (by linarith) hbK hK.le (by norm_num)) ht₂
        (sq_nonneg _) (by positivity)
    have hb₁ : 1≤B := by dsimp [B]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hb₁ (mul_nonneg hB.le hτ.le)]
  · have h := (div_le_iff₀ (mul_pos hc hτ)).mp hL₃
    have hh := mul_le_mul_of_nonneg_left htl (mul_nonneg hc.le hLp.le)
    nlinarith

end RieszChaos.ProofsB
