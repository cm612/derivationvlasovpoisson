module

public import ChaosF.Section7.Proofs.OutImpPair
public import ChaosF.Section7.Proofs.OutFarRow
public import ChaosF.Section2.Proofs.ImpBias

/-! # Centring a reference impulse on a partial step -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset S7

noncomputable def out_imp_bias_const (Cf cf : ℝ) : ℝ :=
  3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf

theorem out_imp_bias {N : ℕ} (hN : 2≤N) (I : Step N) (E : Env)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : I.h = sch1 N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hεd : E.ε N ≤ scD N/16)
    (b : Bool) (c e : ℝ) (hc : c ∈ Icc I.a I.b) (he : e ∈ Icc I.a I.b) (hce : c≤e)
    (Z : Config N) (i : Fin N) :
    let s := I.from' b
    let Y := im_UI χ E.ζ (E.ε N) (scD N) (charge N) E.φ s c e
    ‖∫ u in c..e, outRow (outForce χ E.ζ (E.ε N) (scD N)) E.f u (fun j => I.path E b u (Z j)) univ i‖ ≤
      ‖∑ k ∈ univ.erase i, ii_Y (RepulsiveChaos.markLaw E.f s) Y (Z i) (Z k)‖ +
        (2*|out_imp_bias_const Cf cf|) * (I.h*scD N) := by
  intro s Y
  obtain ⟨hD,hqD,hDh,_,_,_⟩ := out_imp_scales hN hh
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hε : 0<E.ε N := by unfold Env.ε coreRadius; positivity
  have hw := miss_padded hE ht
  have hs := hw (miss_from_mem ht b)
  have h := ir_row_first hχ hE.cut hE.data hE.flow hs (hw hc) (hw he) hε hD N Z univ i
  have heq : ic_W χ E.ζ (E.ε N) (scD N) (charge N) E.φ s c e Set.univ = Y := by
    funext z w
    simp [ic_W,Y]
  change ic_W χ E.ζ (E.ε N) (scD N) (charge N) E.φ (I.from' b) c e Set.univ = Y at heq
  rw [heq] at h
  unfold Step.path
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine norm_nsmul_le.trans ?_
  have hb := ib_bias hχ hE.cut hE.data hE.flow hs (hw hc) (hw he) hε hεd hD N hN (Z i)
  have hcN : ((univ.erase i).card:ℝ) ≤ N := Nat.cast_le.mpr (by simp)
  have hlen : |e-c| ≤ I.h := by rw [abs_of_nonneg (sub_nonneg.mpr hce)]; linarith [hc.1,he.2,ht.length]
  let B := out_imp_bias_const Cf cf
  have hq : 0<(N:ℝ)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ (N:ℝ) * (|B| * (N:ℝ)⁻¹ * (scD N + scD N) * I.h) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hcN (by have := hD.trans_le hDh; positivity))
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self B) hq.le)
        (add_le_add le_rfl hqD) (by positivity) (by positivity)) hlen (abs_nonneg _) (by positivity)
    _ = _ := by unfold B; field_simp; ring

end ChaosF.Proofs
