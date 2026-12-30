module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.CurrentPrimitive
public import ChaosF.Section6.Proofs.CurrentInputs
public import ChaosF.Section6.Proofs.PiAdd
public import RepulsiveChaos.Infra.Flow.Reference

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6 ChaosF.S7

/-- The actual coarse displacement admits a global C¹ extension whose
value and derivative agree throughout the step. We use the padded
window, not a clamp to the physical step, so the derivative at either
physical endpoint is also preserved. -/
theorem current_tcur_extension {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (hN : 2≤N)
    (ha : 0≤L.I.a) (hb : L.I.b≤F.E.T) (hab : L.I.a≤L.I.b) :
    ∃ g : ℝ→Pos,ContDiff ℝ 1 g ∧ ∀ t∈Icc L.I.a L.I.b,
      g t=Tcur F L χ Zh i j t ∧ deriv g t=deriv (Tcur F L χ Zh i j) t := by
  let s := -pad/2
  let b := F.E.T+pad/2
  have hs : s < L.I.a := by dsimp [s]; linarith [hE.data.pad_pos]
  have hbt : L.I.b < b := by dsimp [b]; linarith [hE.data.pad_pos]
  have hsb : s≤b := hs.le.trans (hab.trans hbt.le)
  have hwin : Icc s b⊆paddedWindow F.E.T pad := by
    intro t ht
    dsimp [s,b] at ht
    exact ⟨by linarith [ht.1,hE.data.pad_pos],by linarith [ht.2,hE.data.pad_pos]⟩
  have hwa := hwin (show L.I.a∈Icc s b from ⟨hs.le,hab.trans hbt.le⟩)
  have hpath (k : Fin N) : ContinuousOn (F.path L.I.a Zh k) (Icc s b) := by
    intro t ht
    exact (hE.flow.deriv L.I.a hwa t (hwin ht) (Zh k)).continuousAt.continuousWithinAt
  have he : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hcore := pi_core_continuous hE.cut he
  have hout : Continuous (outForce χ F.E.ζ (F.E.ε N) (rCur L)) := by
    unfold outForce RepulsiveChaos.radialForce
    exact hcore.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hcore)
  let cl := fun t : ℝ=>max s (min t b)
  have hcl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm (t : ℝ) : cl t∈Icc s b := ⟨le_max_left _ _,max_le hsb (min_le_right _ _)⟩
  have hcle (t : ℝ) (ht : t∈Icc s b) : cl t=t := by unfold cl; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hField := dns_reference_clamped_field hE.data cl hcl
    (fun t=>hwin (hclm t))
  have hEc : ContinuousOn (fun t=>ChaosF.E F.E.f t (F.path L.I.a Zh i t).1) (Icc s b) := by
    have h := hField.comp_continuousOn (continuousOn_id.prodMk (hpath i).fst)
    refine h.congr ?_
    intro t ht
    change ChaosF.E F.E.f t _=ChaosF.E F.E.f (cl t) _
    rw [hcle t ht]
  let g := fun t=>charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
      outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Zh i k t).1 -
        ChaosF.E F.E.f t (F.path L.I.a Zh i t).1
  have hg : ContinuousOn g (Icc s b) := by
    unfold g
    apply ContinuousOn.sub _ hEc
    refine ContinuousOn.const_smul ?_ (charge N)
    exact continuousOn_finsetSum _ (fun k _=>hout.comp_continuousOn ((hpath i).sub (hpath k)).fst)
  obtain ⟨G,hG,hGt⟩ := current_primitive_extension g s L.I.a L.I.b b hs hab hbt hg
  have hEq : (fun t=>∫ v in L.I.a..t,(t-v) • g v)=Tcur F L χ Zh i j := by
    funext t
    rfl
  exact ⟨G,hG,fun t ht=>by rw [←hEq]; exact hGt t ht⟩

end ChaosF.Proofs
