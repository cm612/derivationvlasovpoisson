module

public import RieszChaos.ProofsB.Cut.AsmE6bNorm

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- Joint integrability of the actual E6b pieces, with the time window
restricted to the range used in the tapered derivative. -/
def cut_asm_e6b_integrability (D : CutTrial) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    let π := (volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N)
    ∀ i j : Fin N, i < j →
      Integrable (Function.uncurry (cutL D.χ D.row (cut_raw D n N) s i j)) π ∧
      Integrable (Function.uncurry (cut_asm_transport_jet D n s i j)) π ∧
      Integrable (Function.uncurry (cut_asm_switch_jet D n s i j)) π ∧
      Integrable (Function.uncurry (cut_asm_visit_jet D n s i j)) π

/-- E6b follows from the uniform first-norm bounds for the primitive, the
averaged gated prediction, and the three tapered contributions. -/
theorem cut_asm_e6b_of_pieces (hFlow : ∀ D : CutTrial, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hI : ∀ D : CutTrial, cut_asm_e6b_integrability D)
    (hBounds : ∀ D : CutTrial, cut_uniform D (cut_asm_gain_scale D.row) fun n N s B =>
      configL1Norm (D.F N) s (cut_primitive D n N s) ≤ signH D.row N*B ∧
      configL1Norm (D.F N) s (cutA D.row (cutL D.χ D.row (cut_raw D n N)) s) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_transport_jet D n (N := N) s)) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_switch_jet D n (N := N) s)) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_visit_jet D n (N := N) s)) ≤ B) :
    cut_E6b := by
  intro D
  refine ⟨1/12500,by norm_num,?_⟩
  have hScale : (fun N : ℕ => if (D.row.d:ℝ) = 0 then S11.transcostHscale D.row N
      else (N:ℝ)^(-(1/12500:ℝ))) = cut_asm_gain_scale D.row := by
    funext N
    unfold cut_asm_gain_scale
    rw [neg_div]
  rw [hScale]
  unfold cut_uniform
  filter_upwards [hI D,hBounds D] with n hIn hBn
  intro η hη
  obtain ⟨C,hC,HB⟩ := hBn η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hIn,HB,eventually_ge_atTop (1:ℕ)] with N hIN hBN hN
  intro s hs
  exact ⟨(hBN s hs).1,
    (cut_asm_residual_norm D (hFlow D) n hN (hSymbol D N hN) s hs (hIN s hs)).trans
      (hBN s hs).2⟩

/-- The same integrability input gives the joint derivative required by E0. -/
theorem cut_asm_joint_of_e6b_integrability (hFlow : ∀ D : CutTrial, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hI : ∀ D : CutTrial, cut_asm_e6b_integrability D) :
    cut_asm_joint_input := by
  intro D
  filter_upwards [hI D] with n hn
  filter_upwards [hn,eventually_ge_atTop (1:ℕ)] with N hN' hN
  intro s hs
  dsimp only
  intro i j hij
  obtain ⟨hL,hT,hS,hV⟩ := hN' s hs i j hij
  exact cut_asm_moving_joint_of_pieces D (hFlow D) n hN (hSymbol D N hN) s hs hij.ne hL hT hS hV

end RieszChaos.ProofsB
