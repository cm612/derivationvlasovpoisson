module

public import ChaosF.Final.Proofs.ThcCont
public import ChaosF.Final.Proofs.WpoC

/-! # Job WPO, step L: interval integrability of the score sum along the flow

`wpo_int`: for a velocity field `s` of class `VelData` (the bounds of `PotData` without the gradient structure), a datum
`f` of `ChaosData`, `N ≥ 1`, a good configuration `Z₀` and `t ∈ [0,T]`, the map
`u ↦ scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)` is interval integrable on `[0,t]`.

Route (as `thc_cont`): joint continuity of the centred kernel (`gen_centred_jointCont`), continuity of the flow
(`thc_flow_cont`), and continuity of the cutoff force (`thc_coreForce_cont`); the bound `|K| ≤ 2 ε^{-2}` of `wpo_C`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ContDiff

/-- A datum of `ChaosData` is a density datum (the clauses agree). -/
theorem wpo_densData {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ChaosData T pad C c f) :
    DensData T pad C c f where
  T_pos := h.T_pos
  pad_pos := h.pad_pos
  C_pos := h.C_pos
  c_pos := h.c_pos
  smooth4 := h.smooth.of_le (by norm_cast)
  positive := h.positive
  probability := h.probability
  density_derivatives := h.density_derivatives

/-- The score sum of a velocity field along the flow of a good datum is continuous on `[0,T]`. -/
theorem wpo_scoreSum_cont {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {s : ℝ → Phase → Pos}
    (hs : VelData T pad Cs s) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (Z₀ : Config N)
    (hZ : Z₀ ∈ goodInitial ζ β) :
    ContinuousOn (fun u => scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)) (Icc 0 T) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := by unfold coreRadius; exact Real.rpow_pos_of_pos hNpos _
  set K := coreForce ζ (coreRadius β N) with hK
  have hKc : Continuous K := thc_coreForce_cont hζ hε
  have hKodd : ∀ x, K (-x) = -K x := fun x => coreForce_neg ζ _ x
  have hKb : ∀ x, ‖K x‖ ≤ 2 * (coreRadius β N) ^ (-2 : ℝ) := fun x => wpo_coreForce_bound hζ hε x
  have hDf := wpo_densData hf
  have hterm : ∀ i j : Fin N, ContinuousOn (fun u => centredS s f K u
      (particleFlow ζ β u Z₀ i) (particleFlow ζ β u Z₀ j)) (Icc 0 T) := by
    intro i j
    have hc := gen_centred_jointCont hDf hs hKc hKodd hKb
    have hmap : Continuous (fun u : ℝ => (u, particleFlow ζ β u Z₀ i, particleFlow ζ β u Z₀ j)) :=
      continuous_id.prodMk ((thc_flow_cont ζ β Z₀ hZ i).prodMk (thc_flow_cont ζ β Z₀ hZ j))
    refine ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => centredS s f K q.1 q.2.1 q.2.2)
      (f := fun u : ℝ => (u, particleFlow ζ β u Z₀ i, particleFlow ζ β u Z₀ j)) hc hmap.continuousOn ?_
    intro u hu
    exact ⟨⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩, mem_univ _, mem_univ _⟩
  unfold scoreSumS pairSum
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hterm i j

/-- `wpo_int`: the score sum along the flow is interval integrable on `[0,t]`, `t ∈ [0,T]`. -/
theorem wpo_int {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {s : ℝ → Phase → Pos}
    (hs : VelData T pad Cs s) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (Z₀ : Config N)
    (hZ : Z₀ ∈ goodInitial ζ β) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun u => scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀))
      volume 0 t := by
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := uIcc_subset_Icc (left_mem_Icc.2 hf.T_pos.le) ht
  exact (wpo_scoreSum_cont hf hs ζ hζ β hN Z₀ hZ).mono hsub |>.intervalIntegrable

end ChaosF.Proofs
