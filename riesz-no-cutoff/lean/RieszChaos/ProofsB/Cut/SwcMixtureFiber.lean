module

public import RieszChaos.ProofsB.Cut.SwcWeightedMixed
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.Cut.SwcGoodEdge
public import RieszChaos.ProofsB.Cut.TrpSymm

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set Function
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- The mixture density has the pointwise velocity envelope needed by
the mixed-ball fibre estimate. -/
theorem cut_swc_mix_velocity_density (D : CutTrial)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ profileTimeInterval D.T → ∀ z : Phase,
      0 ≤ D.F N s z ∧ D.F N s z * (1+‖z‖)^4 ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ profileTimeInterval D.T → ∀ z : Phase,
      D.F N s z ≤ C*(1+‖velocity z‖^2)^(-2:ℝ) := by
  obtain ⟨C,hC,H⟩ := hdec
  refine ⟨C,hC,?_⟩
  intro N s hs z
  obtain ⟨hn,HB⟩ := H N s hs z
  have hV : ‖velocity z‖ ≤ ‖z‖ := le_max_right _ _
  have h₁ : 1+‖velocity z‖^2 ≤ (1+‖z‖)^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg (velocity z)) hV 2,norm_nonneg z]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 1+‖velocity z‖^2 by positivity) h₁ 2
  have hpos : 0 < (1+‖velocity z‖^2)^2 := by positivity
  rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity),
    Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ hpos]
  exact (mul_le_mul_of_nonneg_left h₂ hn).trans (by convert HB using 1; ring)

set_option maxHeartbeats 700000 in
/-- Both omitted-label first moments for the transported mixture. -/
theorem cut_swc_mixture_fiber (D : CutTrial)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ profileTimeInterval D.T → ∀ z : Phase,
      0 ≤ D.F N s z ∧ D.F N s z * (1+‖z‖)^4 ≤ C)
    {η : ℝ} (hscore : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      ∀ z : Phase, ‖D.a N t z‖ ≤ C*(N:ℝ)^η) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ i j : Fin N, i ≠ j →
      ∀ e : Fin N × Bool, ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z : Config N,
      let q := cut_swc_omitted i j e
      let G := {z : Phase | update Z q z ∈ cut_chart_good D s N}
      let P (z : Phase) := ENNReal.ofReal |cutEta D.χ D.row N u *
          cut_raw D n N s i j u (update Z q z)|
      let μ := vlasovMeasure (D.F N) s
      (∫⁻ z in G, P z ∂μ) ≤ ENNReal.ofReal (C₀ * (N : ℝ)^η * signRstar D.row N ^ (1+(D.row.d : ℝ))) ∧
      ∀ ζ : Pos, (∫⁻ z in G, ENNReal.ofReal ‖rieszKernel D.α (ζ-position z)‖ * P z ∂μ) ≤
        ENNReal.ofReal (C₁ * (N : ℝ)^η * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) := by
  have hf := cut_path_trial D
  obtain ⟨A,hA,HA⟩ := cut_swc_mix_velocity_density D hdec
  obtain ⟨B,hB,HB⟩ := hscore
  obtain ⟨C₁,C₀,hC₁,hC₀,H⟩ := cut_swc_sgc_moments_restrict D hf
  refine ⟨C₀*A*(2*B),C₁*A*(2*B),by positivity,by positivity,?_⟩
  filter_upwards [H,HB,eventually_ge_atTop (1:ℕ)] with N HN HB hN
  intro s hs n hn i j hij e u hu Z q G P μ
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have hρ := D.meas N hN s hs'
  have hG : MeasurableSet G :=
    (cut_path_good_meas D.hα hf D.hχ D.hrow D.flow hs N).preimage (measurable_update Z)
  let b := 2*B*(N : ℝ)^η
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsym (i' j' : Fin N) (z : Phase) (_hz : z ∈ G) :
      let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i' j' i' u (update Z q z)
      let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i' j' j' u (update Z q z)
      ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ b := by
    intro zi zj
    have H := HB _ (flowClamp_mem D.hT (s+u))
    exact (norm_sub_le _ _).trans (by dsimp [b]; linarith [H zi,H zj])
  have hcenter (ζ : Pos) (z : Phase) :
      ‖rieszKernel D.α (ζ-position z)‖ = ‖rieszKernel D.α (position z-ζ)‖ := by
    rw [show ζ-position z = -(position z-ζ) by abel, rieszKernel_neg, norm_neg]
  have hmul (ζ : Pos) (z : Phase) : ENNReal.ofReal ‖rieszKernel D.α (ζ-position z)‖ * P z =
      ENNReal.ofReal (|cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z q z)| *
        ‖rieszKernel D.α (position z-ζ)‖) := by
    rw [hcenter, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_comm _ _
  rcases e with ⟨k,edge⟩
  cases edge
  · have hq : q = j := rfl
    subst q
    have H (ζ : Pos) := HN s hs n hn i j hij u hu Z (D.F N s) hρ A hA
      (HA N s hs') b hb ζ G hG Subset.rfl (hsym i j)
    refine ⟨(H 0).1.trans_eq (by unfold b; congr 1; ring),?_⟩
    intro ζ
    simp_rw [hmul]
    exact (H ζ).2.trans_eq (by unfold b; congr 1; ring)
  · have hq : q = i := rfl
    subst q
    dsimp only [P]
    simp_rw [cut_triple_raw_symm D n N s i j u]
    have H (ζ : Pos) := HN s hs n hn j i hij.symm u hu Z (D.F N s) hρ A hA
      (HA N s hs') b hb ζ G hG Subset.rfl (hsym j i)
    refine ⟨(H 0).1.trans_eq (by unfold b; congr 1; ring),?_⟩
    intro ζ
    simp_rw [hcenter, mul_comm (ENNReal.ofReal ‖rieszKernel D.α (position _ - ζ)‖),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact (H ζ).2.trans_eq (by unfold b; congr 1; ring)

end RieszChaos.ProofsB
