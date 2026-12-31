module

public import RieszChaos.ProofsB.Cut.AsmE6bRows
public import RieszChaos.ProofsB.Cut.AsmGateIntegrable
public import RieszChaos.ProofsB.Cut.AsmGateL1
public import RieszChaos.ProofsB.S11Scale

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

set_option maxHeartbeats 750000 in
/-- The actual corrections to the primitive and the averaged pair term
are bounded at the E6b scale by E4 and E5. -/
theorem cut_asm_gate_rows (E4 : cut_E4) (E5 : cut_E5)
    (D : CutTrial) (hf : cut_flow_smooth D)
    (ha : ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hraw : cut_asm_raw_integrable_at D) :
    cut_asm_gate_at D := by
  have H₁ := E4 D
  have H₂ := E5 D
  have H₃ := cut_asm_triple_l1 E5 D
  unfold cut_asm_gate_at cut_uniform
  filter_upwards [H₁,H₂,H₃,hraw] with n hn₁ hn₂ hn₃ hraw
  intro η hη
  obtain ⟨C₄,hC₄,H₄⟩ := hn₁ η hη
  obtain ⟨C₀,hC₀,H₀⟩ := hn₂ η hη
  obtain ⟨C₅,hC₅,H₅⟩ := hn₃ η hη
  refine ⟨C₅+5*C₄/2,by positivity,?_⟩
  filter_upwards [H₄,H₀,H₅,hraw,eventually_ge_atTop (1:ℕ),
    S11.eventually_forty_m_le_h D.row D.hrow] with N H₄ H₀ H₅ hraw hN hmh
  intro s hs
  let h := signH D.row N
  let m := signm D.row N
  let G := cut_asm_gain_scale D.row N
  let rate := (N:ℝ)^η*G
  have hm : 0 < m := signm_pos D.row hN
  have hh : 0 < h := signH_pos D.row hN
  have hlh : 20*m ≤ h := by linarith only [hm,hmh]
  have hmh' : m ≤ h := by linarith only [hm,hmh]
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let β : ℝ → ℝ := fun u => 1-u/h
  have hβ : Continuous β := continuous_const.sub (continuous_id.div_const _)
  have hβb (u : ℝ) (hu : u ∈ Ioc 0 h) : |β u| ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := cut_asm_taper_bounds hh ⟨hu.1.le,hu.2⟩
    simpa only [β,abs_of_nonneg h₀] using h₁
  have hβlate (u : ℝ) (hu : u ∈ Ioc (20*m) h) : |β u| ≤ 1 :=
    hβb u ⟨lt_of_le_of_lt (by positivity) hu.1,hu.2⟩
  have hI := fun i j hij => cut_asm_two_visit_integrable D n hN s hs' i j (hraw s hs i j hij)
  have hK₄ : C₄*(N:ℝ)^η*cut_two_scale D.row N ≤ 5*C₄*rate :=
    (mul_le_mul_of_nonneg_left (cut_asm_two_visit_rate D.row D.hrow hN) (by positivity)).trans_eq (by
      unfold rate G
      ring)
  have hE₄ := (H₄ s hs).trans hK₄
  have hΘ : Measurable (Function.uncurry (switchC D.χ D.row N)) :=
    (swi_C_contDiff D.hχ D.row hN).continuous.measurable
  have hΘb (z w : Phase) : |switchC D.χ D.row N z w| ≤ switchS D.row N z w := by
    rw [abs_of_nonneg (swi_C_nonneg D.hχ D.row N z w)]
    exact swi_C_le_S D.hχ D.row N z w
  have hE₅ (γ : ℝ → ℝ) (hγ : Measurable γ) (hγb : ∀ u, |γ u| ≤ 1) :
      Integrable (fun Z => (cut_triple D n N s γ (switchC D.χ D.row N) Z)^2)
        (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s (cut_triple D n N s γ (switchC D.χ D.row N)) ≤ C₅*(N:ℝ)^η*G :=
    ⟨(H₀ s hs γ hγ hγb _ hΘ hΘb).1,H₅ s hs γ hγ hγb _ hΘ hΘb⟩
  have hG : 0 ≤ G := by
    unfold G cut_asm_gain_scale S11.transcostHscale
    split_ifs <;> positivity
  have hC : 0 ≤ (C₅+5*C₄/2)*rate := by unfold rate; positivity
  have hcost : m*(C₅*(N:ℝ)^η*G+5*C₄*rate/2) ≤ h*((C₅+5*C₄/2)*(N:ℝ)^η*G) := by
    calc
      _ = m*((C₅+5*C₄/2)*rate) := by unfold rate; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hmh' hC).trans_eq (by unfold rate; ring)
  refine ⟨cut_asm_gate_correction_integrable D n hN s hs' β hβ.measurable hβb (hraw s hs),
    cut_asm_gate_correction_integrable D n hN s hs' (fun _ => 1) measurable_const
      (fun _ _ => by norm_num) (hraw s hs), ?_,?_⟩
  · exact (cut_asm_gate_l1 D hf n hN (ha N hN) s hs'
      (5*C₄*rate) (C₅*(N:ℝ)^η*G) hlh hI hE₄ hE₅ β hβ hβlate).trans hcost
  · exact (cut_asm_gate_l1 D hf n hN (ha N hN) s hs'
      (5*C₄*rate) (C₅*(N:ℝ)^η*G) hlh hI hE₄ hE₅
      (fun _ => 1) continuous_const (fun _ _ => by norm_num)).trans hcost

end RieszChaos.ProofsB
