module

public import RieszChaos.ProofsB.SoftReverse.SdoDefs
public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SdySetup
public import RieszChaos.ProofsB.SoftReverse.Sdv3Zero

/-! # Auxiliary constructions for `sdvc_input`: weakening of constants and the degenerate
operators at `d = 0` (prefix `sdvc_`) -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- Weakening of the constants of a reversed-kernel term. -/
def sdvc_weaken {μ : Measure Phase} {ℓ a b c a' b' c' : ℝ} (r : RvsRevKernel μ ℓ a b c)
    (ha : a ≤ a') (hb : b * ℓ ≤ b' * ℓ) (hc : c ≤ c') : RvsRevKernel μ ℓ a' b' c' where
  H := r.H
  𝒞 := r.𝒞
  D := r.D
  meas := r.meas
  symm := r.symm
  centred := r.centred
  bdd := fun z w => (r.bdd z w).trans ha
  rowL2 := fun z => (r.rowL2 z).trans hb
  rep := r.rep
  norm_le := r.norm_le.trans hc
  inv_left := r.inv_left
  inv_right := r.inv_right
  hsD := r.hsD
  res := r.res

/-- Monotonicity of `SdyData` in the constant. -/
lemma sdvc_data_mono {C C' d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : SdyData C d T χ g Φ) (hC : C ≤ C') (hT : 4 * C' * T ≤ 1) :
    SdyData C' d T χ g Φ where
  C_one := h.C_one.trans hC
  d_pos := h.d_pos
  d_le := h.d_le
  T_pos := h.T_pos
  T_small := hT
  cutoff := h.cutoff
  ker := fun x => (h.ker x).trans
    (mul_le_mul_of_nonneg_right hC (sdyE_nonneg _ _ h.d_pos _))
  ker_deriv := fun x => (h.ker_deriv x).trans
    (mul_le_mul_of_nonneg_right hC (sdyE_nonneg _ _ h.d_pos _))
  frame := h.frame
  classical := h.classical
  regularity := h.regularity
  pos := h.pos
  prob := h.prob
  decay := fun j hj t ht z => (h.decay j hj t ht z).trans hC
  field := fun t ht x => (h.field t ht x).trans hC
  field_lip := fun t ht x y => (h.field_lip t ht x y).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  score := fun t ht z => (h.score t ht z).trans hC
  score_lip := fun t ht z z' => (h.score_lip t ht z z').trans
    (mul_le_mul_of_nonneg_right hC dist_nonneg)
  flow_lip := fun t ht s hs z z' => (h.flow_lip t ht s hs z z').trans
    (mul_le_mul_of_nonneg_right hC dist_nonneg)
  taylor := fun t ht s hs z z' => (h.taylor t ht s hs z z').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) dist_nonneg)

/-- Monotonicity of `SdyOps` in the constant. -/
def sdvc_ops_mono {C C' d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (O : SdyOps C d T μ W) (hC : C ≤ C') (hd : 0 ≤ d) : SdyOps C' d T μ W where
  Tt := O.Tt
  U := O.U
  P := O.P
  T_rep := O.T_rep
  T_cont := O.T_cont
  T_norm := fun s hs => (O.T_norm s hs).trans hC
  prop := O.prop
  U_norm := fun t ht s hs => (O.U_norm t ht s hs).trans hC
  U_sub := fun t ht s hs => (O.U_sub t ht s hs).trans
    (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  U_cont := O.U_cont
  P_rep := O.P_rep
  P_symm := O.P_symm
  P_centred := O.P_centred
  P_cont := O.P_cont
  P_C1 := O.P_C1
  P_diag := O.P_diag
  P_volterra := O.P_volterra
  P_sup := fun s hs t ht z z' => (O.P_sup s hs t ht z z').trans
    (div_le_div_of_nonneg_right hC hd)
  P_sup' := fun s hs t ht z z' => (O.P_sup' s hs t ht z z').trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (abs_nonneg _)) (sq_nonneg _))
  P_op := fun s hs t ht => (O.P_op s hs t ht).trans
    (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  spectral := O.spectral

/-- At scale `d = 0` the regularised pulled-back kernel vanishes. -/
lemma sdvc_W_zero (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (z z' : Phase) : sdyW χ 0 g Φ s z z' = 0 := by
  have hk : ∀ x : Pos, regularisedKernel 2 χ 0 x = 0 := fun x => by
    simp [regularisedKernel]
  simp [sdyW, regularisedPulledBackKernel, regularisedLinearisedKernel, regularisedForceKernel,
    regularisedRieszField, hk]

/-- The degenerate operators for a vanishing kernel at `d = 0`. -/
lemma sdvc_dummy_ops (C' T : ℝ) (hC : 1 ≤ C') (μ : Measure Phase) (W : ℝ → Phase → Phase → ℝ)
    (hW : ∀ s z z', W s z z' = 0) : Nonempty (SdyOps C' 0 T μ W) := by
  have h0C : (0 : ℝ) ≤ C' := zero_le_one.trans hC
  have hrep : ∀ s, RepresentsIntegralOperator (W s) (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
    intro s f
    simp only [hW, zero_mul, integral_zero]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx => by simpa using hx
  have hP0 : ∀ s t : ℝ, P_R (fun _ _ => (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) s t = 0 := by
    intro s t
    unfold P_R
    have : ContinuousLinearMap.adjoint (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) = 1 := by
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
    rw [this, sub_eq_zero]
    ext f
    simp
  have hA : ∀ t : ℝ, A_t_R (fun _ _ => (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) t = 0 := by
    intro t
    unfold A_t_R
    rw [hP0, neg_zero]
  refine ⟨{
    Tt := fun _ => 0
    U := fun _ _ => 1
    P := fun _ _ _ _ => 0
    T_rep := fun s _ => hrep s
    T_cont := continuousOn_const
    T_norm := fun s _ => by simpa using h0C
    prop := ?_
    U_norm := fun t _ s _ => (ContinuousLinearMap.norm_id_le).trans hC
    U_sub := fun t _ s _ => by simpa using mul_nonneg h0C (abs_nonneg _)
    U_cont := continuousOn_const
    P_rep := fun s _ t _ => ?_
    P_symm := fun _ _ _ _ _ _ => rfl
    P_centred := fun _ _ _ _ => ⟨fun _ => by simp, fun _ => by simp⟩
    P_cont := continuousOn_const
    P_C1 := fun _ _ _ _ => contDiff_const
    P_diag := fun _ _ _ _ => rfl
    P_volterra := fun _ _ _ _ _ _ => by simp [hW]
    P_sup := fun _ _ _ _ _ _ => by simp
    P_sup' := fun _ _ _ _ _ _ => by simp
    P_op := fun s _ t _ => by
      rw [hP0, norm_zero]
      exact mul_nonneg h0C (abs_nonneg _)
    spectral := fun t _ => by rw [hA]; exact hasSpectralResolution_zero }⟩
  · exact
      { identity := fun _ _ => rfl
        composition := fun _ _ _ _ _ _ => by
          rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
        integral_eq := fun _ _ _ _ _ => by simp
        integrable := fun _ _ _ _ _ => by simp
        represents := fun t _ => hrep t }
  · rw [hP0]
    intro f
    simp only [zero_mul, integral_zero]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx => by simpa using hx

end RieszChaos.ProofsB
