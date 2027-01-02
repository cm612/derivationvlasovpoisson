module

public import VPFPChaos.Tracking.Core.Interface
public import VPFPChaos.Tracking.Core.Kolm.Defs

/-!
# Open plan: the backward core of a `RefData` datum from `trkC_FlowSmooth`

Target: `trkC_backwardCore_of_flowSmooth`, the implication `trkC_FlowSmooth → trkP3_BackwardCore_of_RefData`.

The backward test is `U s z = ∫ J_a(y, (Φ^w_{s,t} z).1) dW(w)` (`trkCK_U`).  Its generator is
`trkCK_Lop`, the operator `v·∇_x + E(s,x)·∇_v + ν Δ_v` of the pde field of `trkP3_BackwardCore`.

The statements below are the lemma chain of the plan.  Every `sorry` here is an open lemma;
the last theorem is assembled from them.  The file is a plan, not a finished file.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal

/-- Open (L1): the kernel `x ↦ J_a(y,x)` is smooth with bounded derivatives of every order. -/
theorem trkCK_Ja_cd {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (y : Pos) (jc : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => trkP3_Ja φ a y x jc) ∧
      ∀ j : ℕ, ∃ M : ℝ, ∀ x : Pos,
        ‖iteratedFDeriv ℝ j (fun x : Pos => trkP3_Ja φ a y x jc) x‖ ≤ M := by
  sorry

/-- Open (L2): from `trkC_FlowSmooth` and (L1), the integrand `z ↦ J_a(y,(Φ^w_{s,t} z).1)` is `C⁴`
with derivatives of orders `1..4` bounded uniformly in `w, s, t, z`. -/
theorem trkCK_integrand_cd {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hF : trkC_FlowSmooth)
    (hT : 0 < T) (hν0 : 0 ≤ ν)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3) :
    ∀ n : ℕ, ∃ M : ℝ, ∀ (w : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      ContDiff ℝ n (fun z : Phase => trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ z : Phase,
        ‖iteratedFDeriv ℝ j
          (fun z : Phase => trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) z‖ ≤ M := by
  sorry

/-- Open (L3, phase regularity): for each `n` and each `s ∈ [0,t]`, `U s` is `Cⁿ` in `z`, with derivatives
of orders `0..n` bounded by one constant.  Differentiation under the integral in `w`. -/
theorem trkCK_U_phase_reg {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hF : trkC_FlowSmooth)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ n : ℕ, ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) t,
      ContDiff ℝ n (trkCK_U hField hT.le hν0 φ a y jc W t s) ∧
      ∀ j : ℕ, j ≤ n → ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (trkCK_U hField hT.le hν0 φ a y jc W t s) z‖ ≤ K := by
  sorry

/-- Open (L4): for fixed noise `w`, the flow endpoint `s ↦ Φ^w_{s,t} z` is continuous on `[0,t]`.
Not in the project: `trkP3_refFlow_continuous_eval_s` is continuity at a fixed `s` only. -/
theorem trkCK_flowMap_continuousOn_s {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (w : C(ℝ≥0, Pos)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (z : Phase) :
    ContinuousOn (fun s : ℝ => trkS2_flowMap hField hT.le hν0 w s t z) (Icc 0 t) := by
  sorry

/-- Open (L5): joint continuity on the slab of `U` and of all its `z`-derivatives.
Needs (L4) for the derivative flow, which is not yet in the project. -/
theorem trkCK_U_continuousOn {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hF : trkC_FlowSmooth)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (j : ℕ) :
    ContinuousOn (fun p : ℝ × Phase =>
      iteratedFDeriv ℝ j (trkCK_U hField hT.le hν0 φ a y jc W t p.1) p.2) (Icc 0 t ×ˢ univ) := by
  sorry

/-- Open (L6, Markov property): `U s z = ∫ U r (Φ^w_{s,r} z) dW(w)` for `s ≤ r ≤ t`.  Uses the flow
property, locality of the flow on `[s,r]` and `[r,t]` in the noise, and independence of the past and
the future increments of the Wiener measure (`indepFun_restr_incr` in `Dynkin/Space.lean`). -/
theorem trkCK_markov {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (y : Pos) (jc : Fin 3)
    {W : Measure C(ℝ≥0, Pos)} (hWien : IsWienerMeasure W) {t s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htT : t ≤ T) (z : Phase) :
    trkCK_U hField hT.le hν0 φ a y jc W t s z =
      ∫ w : C(ℝ≥0, Pos), trkCK_U hField hT.le hν0 φ a y jc W t r
        (trkS2_flowMap hField hT.le hν0 w s r z) ∂W := by
  sorry

/-- Open (L7, generator expansion): for `g` of class `C³` with derivatives of orders `1..3` and
the function itself bounded by `K`, `E g(Φ^w_{s,s+h} z) = g z + h L_s g z + o(h)` at each fixed `z`,
uniformly in `s` and in `g` of this class (the threshold `δ` depends on `z`, not on `g`).  Proof:
cubic Taylor expansion at `z` along the flow increment; the third moments are `O(h^{3/2})`. -/
theorem trkCK_generator_expansion {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {W : Measure C(ℝ≥0, Pos)} (hWien : IsWienerMeasure W) (K : ℝ) (hK : 0 ≤ K) (z : Phase)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Phase → ℝ, ContDiff ℝ 3 g →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z : Phase, ‖iteratedFDeriv ℝ j g z‖ ≤ K) →
      (∀ z : Phase, |g z| ≤ K) →
      ∀ (s h : ℝ), 0 ≤ s → 0 < h → h ≤ δ → s + h ≤ T → ∀ z : Phase,
        |(∫ w : C(ℝ≥0, Pos), g (trkS2_flowMap hField hT.le hν0 w s (s + h) z) ∂W)
          - g z - h * trkCK_Lop E ν s g z| ≤ ε * h := by
  sorry

/-- Open (L8, backward equation): on `Ioo 0 t`, the right derivative in `s` is `-L_s U`.  Follows
from (L5), (L6), (L7) and the fact that a continuous function with continuous right derivative is `C¹`
(`constant_of_has_deriv_right_zero` on `U s z + ∫ L_r U`). -/
theorem trkCK_pde {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hF : trkC_FlowSmooth)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    {W : Measure C(ℝ≥0, Pos)} (hWien : IsWienerMeasure W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ s ∈ Ioo (0 : ℝ) t, ∀ z : Phase,
      fderiv ℝ (fun r : ℝ => trkCK_U hField hT.le hν0 φ a y jc W t r z) s 1
        + inner ℝ z.2 (gradient (fun x => trkCK_U hField hT.le hν0 φ a y jc W t s (x, z.2)) z.1)
        + inner ℝ (E s z.1) (gradient (fun v => trkCK_U hField hT.le hν0 φ a y jc W t s (z.1, v)) z.2)
        + ν * Laplacian.laplacian (fun v => trkCK_U hField hT.le hν0 φ a y jc W t s (z.1, v)) z.2 = 0 := by
  sorry

/-- Open (L9, joint `C²`): `U` is `C²` on the slab `[0,t] × Phase`.  Needs continuity of the
`z`-derivatives up to order 4 and of the `s`-derivatives (obtained from (L8)), which is not yet in the
project.  See the plan, step (6). -/
theorem trkCK_contDiffOn {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hF : trkC_FlowSmooth)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    {W : Measure C(ℝ≥0, Pos)} (hWien : IsWienerMeasure W) [IsProbabilityMeasure W] {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    ContDiffOn ℝ 2 (fun p : ℝ × Phase => trkCK_U hField hT.le hν0 φ a y jc W t p.1 p.2)
      (Icc 0 t ×ˢ univ) := by
  sorry

/-- **Target.**  `trkC_FlowSmooth` implies `trkP3_BackwardCore_of_RefData`, assembled from the open
lemmas above.  The `phase_reg` field is (L3), the `pde` field is (L8), `contDiffOn` is (L9). -/
theorem trkC_backwardCore_of_flowSmooth (hF : trkC_FlowSmooth) :
    trkP3_BackwardCore_of_RefData := by
  intro T C₀ m κ ν C₀' N hT hm hκ hN φ hφ fIn W E γ hD hField hν0 hν1 t ht y jc
  have : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have ha : 0 < trkP3_a N := trkP3_a_pos hN
  obtain ⟨K, hK⟩ := trkCK_U_phase_reg (W := W) hF hT hν0 hν1 hD.E_smooth hD.E_deriv_bounded hField
    hφ ha y jc ht 3
  exact
    { contDiffOn := trkCK_contDiffOn hF hT hν0 hν1 hD.E_smooth hD.E_deriv_bounded hField hφ ha y jc
        hD.wiener ht
      pde := trkCK_pde hF hT hν0 hν1 hD.E_smooth hD.E_deriv_bounded hField hφ ha y jc hD.wiener ht
      phase_reg := ⟨K, fun s hs => ⟨by exact_mod_cast (hK s hs).1,
        fun j _ hj3 z => (hK s hs).2 j (by exact_mod_cast hj3) z⟩⟩ }

end VPFPChaos.Tracking.Core
