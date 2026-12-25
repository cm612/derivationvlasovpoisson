module

public import RieszChaos.ProofsB.Mid.MidCenterImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- N3 centered impulse (raw-minus-mean representation of N1's A). -/
noncomputable def midCenteredImpulse (α : ℝ) (χ : ℝ→ℝ) (c B ν L s : ℝ)
    (f : ℝ→Phase→ℝ) (Φ : ℝ→ℝ→Phase→Phase) (w : ℝ→ℝ) (z z' : Phase) : Pos :=
  midRawImpulse α χ c B ν L s Φ w z z' -
    ∫ u in (0:ℝ)..L,w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z)

/-- N3 analytic bounds for the centered impulse with the exact
powers of the manuscript. The only missing N2 inputs are the
uniform first absolute row and time integrability of the mean. -/
theorem mid_centered_impulse_bounds {α T d M : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hd : α≤2-d) (hM : 0≤M) (h : StrongProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ 0≤C ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0<L→L≤L₀→s+L≤T+1→
      ∀ c B ν : ℝ,0<c→c≤B→c≤1→0<ν→ν≤1→
      (∀ t∈Icc s (s+L),∀ z,Integrable (fun q=>f t q*‖midAnnulusRaw α χ c B ν z q‖) volume)→
      (∀ t∈Icc s (s+L),∀ z,∫ q,f t q*‖midAnnulusRaw α χ c B ν z q‖≤M)→
      ∀ w : ℝ→ℝ,Continuous w→(∀ u∈Icc 0 L,|w u|≤1)→
      (∀ z,IntervalIntegrable (fun u=>w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z)) volume 0 L)→
      let A := midCenteredImpulse α χ c B ν L s f Φ w
      (∀ z z',‖A z z'‖≤C*c^(-1+d)/ν) ∧
      (∀ x y v v' b : Pos,‖A (x,v') (y,v'+b)-A (x,v) (y,v+b)‖≤
        C*(L+L^3*c^(-2+d)/ν)*‖v'-v‖) := by
  obtain ⟨L₁,hL₁,H₁⟩ := mid_annulus_raw_impulse hα h.toBaseProfile hframe
  obtain ⟨L₂,D,hL₂,hD,HD⟩ := mid_raw_impulse_common_lip hα h.toBaseProfile hframe hχ
  obtain ⟨E,hE,HE⟩ := mid_annulus_mean_impulse hα h hframe hχ
  let C₀ := 10*(2:ℝ)^α/(1-(2:ℝ)^(1-α))
  have hC₀ : 0≤C₀ := by
    have hq : (2:ℝ)^(1-α)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    unfold C₀; positivity
  let C := C₀+M+D+E*M
  refine ⟨min 1 (min L₁ L₂),C,by positivity,by unfold C; positivity,?_⟩
  intro s hs L hL hLL htime c B ν hc hB hc1 hν hν1 hI hR w hw hwb hInt A
  have hL_1 : L≤1 := hLL.trans (min_le_left _ _)
  have hL_2 : L≤L₁ := hLL.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL_3 : L≤L₂ := hLL.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨HV,HL⟩ := HE s hs L hL htime c B ν M hc hB hν hM hI hR w hwb hInt
  have hp1 : c^(1-α)≤c^(-1+d) := Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)
  have hp2 : c^(-α)≤c^(-2+d) := Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)
  have hp3 : 1≤c^(-1+d) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc1 (by linarith)
  have hp4 : 1≤c^(-1+d)/ν := (le_div_iff₀ hν).mpr (by linarith)
  constructor
  · intro z z'
    have hr := H₁ s hs L hL.le hL_2 htime z z' c B ν hc hB hν χ hχ w hwb
    have hraw : ‖midRawImpulse α χ c B ν L s Φ w z z'‖≤C₀*c^(-1+d)/ν := by
      refine hr.trans ?_
      have HH := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hC₀) hν.le
      convert HH using 1
      unfold C₀
      ring
    have hmean : M*L≤M*(c^(-1+d)/ν) := mul_le_mul_of_nonneg_left (hL_1.trans hp4) hM
    exact (norm_sub_le _ _).trans ((add_le_add hraw ((HV z).trans hmean)).trans (by
      have H := mul_le_mul_of_nonneg_right (show C₀+M≤C by unfold C; nlinarith [mul_nonneg hE hM])
        (show 0≤c^(-1+d)/ν by positivity)
      convert H using 1 <;> ring))
  · intro x y v v' b
    let F := fun z : Phase=>∫ u in (0:ℝ)..L,w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z)
    have hraw := HD s hs L hL hL_3 htime c B ν hc hB hν w hw hwb x y v v' b
    have hraw' : ‖midRawImpulse α χ c B ν L s Φ w (x,v') (y,v'+b)-
        midRawImpulse α χ c B ν L s Φ w (x,v) (y,v+b)‖ ≤ D*(L^3*c^(-2+d)/ν)*‖v'-v‖ :=
      hraw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) hν.le) hD) (norm_nonneg _))
    have heq : A (x,v') (y,v'+b)-A (x,v) (y,v+b)=
        (midRawImpulse α χ c B ν L s Φ w (x,v') (y,v'+b)-
          midRawImpulse α χ c B ν L s Φ w (x,v) (y,v+b))-(F (x,v')-F (x,v)) := by
      change _ - _ = _
      unfold A midCenteredImpulse F
      abel
    rw [heq]
    refine (norm_sub_le _ _).trans ((add_le_add hraw' (HL x v v')).trans ?_)
    have H₁ := mul_le_mul_of_nonneg_right (show D≤C by unfold C; nlinarith [mul_nonneg hE hM])
      (show 0≤(L^3*c^(-2+d)/ν)*‖v'-v‖ by positivity)
    have H₂ := mul_le_mul_of_nonneg_right (show E*M≤C by unfold C; linarith)
      (show 0≤L*‖v'-v‖ by positivity)
    nlinarith only [H₁,H₂]

end RieszChaos.ProofsB
