module
public import ChaosF.Section7.Proofs.ArrProbeFineGrid
public import ChaosF.Section7.Proofs.CurShiftConditionalVolume

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The predictor may couple all active offsets. Its joint volume
estimate already handles this, including the current interval.
The coarse speed hypothesis follows from any nonempty fine fibre. -/
theorem cur_pred_family_volume {F : Pred} {N k : ℕ} (s b : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hb : b≤F.θ) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2)≤1/4)
    (hsv : 2*Cf*scTau N≤scBf N/8)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2)
    (hrspace : 16*scRf N≤scBf N) (hρ : 2*scRho N≤scRf N)
    (r : ℝ) (hr : 0<r) (hrρ : r≤scRho N)
    (Z : Config N) (M : Fin k→Fin N×Fin N) (hM : IsMatching M)
    (j : Fin k↪Fin N) (hj : ∀ e,j e=(M e).1) :
    let Zx := fun x : Fin k→Pos=>shift Z (Function.extend j x 0)
    volume {x : Fin k→Pos | (∀ e,‖x e‖≤1) ∧ ∀ e,
      scBf N<‖(F.rel s (Zx x) (M e).1 (M e).2 F.α).2‖ ∧
      ∃ t∈Icc s b,‖(F.dz s (Zx x) (M e).1 (M e).2 t).1‖≤2*r}≤
      ENNReal.ofReal ((202*24^3*(r/scRf N)^2)^k) := by
  classical
  intro Zx
  let E := {x : Fin k→Pos | (∀ e,‖x e‖≤1) ∧ ∀ e,
      scBf N<‖(F.rel s (Zx x) (M e).1 (M e).2 F.α).2‖ ∧
      ∃ t∈Icc s b,‖(F.dz s (Zx x) (M e).1 (M e).2 t).1‖≤2*r}
  change volume E≤_
  by_cases hE : E.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hE,measure_empty]; exact bot_le
  obtain ⟨x,hx,hf⟩ := hE
  have hξ : ∀ i,‖(Function.extend j x 0) i‖≤1 := by
    intro i
    by_cases hi : i∈Set.range j
    · obtain ⟨e,rfl⟩ := hi
      rw [j.injective.extend_apply]; exact hx e
    · rw [Function.extend_apply' _ _ _ hi]; simp
  have hb0 : 0<scBf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
  have hfast (e : Fin k) : scBf N/4≤‖(F.rel s Z (M e).1 (M e).2 F.α).2‖ :=
    (arr_probe_motion s Z P Bs T pad Cf cf hF hexp hs hrspace _ hξ _ _
      (by linarith [(hf e).1])).1
  have hrR : r≤scRf N := by linarith
  have H := arr_probe_fine_grid s Z M hM j hj P Bs T pad Cf cf hF hexp hsmall
    (b:=s) (T':=b) (z:=r) (κ:=2) le_rfl hb hr hrρ hrR (by norm_num) hρ hsv hs hrspace hfast
  refine (measure_mono ?_).trans (H.trans_eq (by norm_num))
  rintro y ⟨hy,hyf⟩
  refine ⟨hy,?_⟩
  intro e
  dsimp only
  rw [←cur_probe_extend_sub]
  exact ⟨by linarith [(hyf e).1],(hyf e).2⟩

end ChaosF.Proofs
