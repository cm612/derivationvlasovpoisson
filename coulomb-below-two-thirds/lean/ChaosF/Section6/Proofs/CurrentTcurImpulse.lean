module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.CurrentTcurExtension
public import ChaosF.Section6.Proofs.CurrentInputs
public import ChaosF.Section6.Proofs.PiAdd
public import RepulsiveChaos.Infra.Flow.Reference

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory Filter ChaosF.S6 ChaosF.S7
open scoped Topology

/-- The actual coarse displacement admits a global C¹ extension whose
value and derivative agree throughout the step. We use the padded
window, not a clamp to the physical step, so the derivative at either
physical endpoint is also preserved. -/
theorem current_tcur_impulse_deriv {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (hN : 2≤N)
    (ha : 0≤L.I.a) (hb : L.I.b≤F.E.T) (hab : L.I.a≤L.I.b) :
    ∀ t∈Icc L.I.a L.I.b, HasDerivAt (Tcur F L χ Zh i j)
      (∫ u in L.I.a..t,charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
        outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Zh i k u).1 -
          ChaosF.E F.E.f u (F.path L.I.a Zh i u).1) t := by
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
  let g' := g ∘ cl
  have hg' : Continuous g' := hg.comp_continuous hcl hclm
  let D := fun t=>∫ v in L.I.a..t,(t-v) • g' v
  intro t ht
  have hloc : D =ᶠ[nhds t] Tcur F L χ Zh i j := by
    filter_upwards [Ioo_mem_nhds (hs.trans_le ht.1) (ht.2.trans_lt hbt)] with z hz
    unfold D Tcur
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v∈Icc s b := by
      rw [Set.uIcc] at hv
      exact ⟨(le_min hs.le hz.1.le).trans hv.1,hv.2.trans (max_le (hab.trans hbt.le) hz.2.le)⟩
    change (z-v) • g' v=(z-v) • g v
    rw [show g' v=g v from congrArg g (hcle v hv')]
  have hder := ((current_primitive_c1 g' L.I.a hg').2 t).congr_of_eventuallyEq hloc.symm
  have hEq : (∫ v in L.I.a..t,g' v)=(∫ v in L.I.a..t,g v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ht.1] at hv
    exact congrArg g (hcle v ⟨hs.le.trans hv.1,hv.2.trans (ht.2.trans hbt.le)⟩)
  rw [hEq] at hder
  exact hder

/-- A uniform impulse bound on a closed step simultaneously caps the
displacement and its derivative, including the endpoints. -/
theorem current_tcur_from_impulse {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (hN : 2≤N)
    (ha : 0≤L.I.a) (hb : L.I.b≤F.E.T) (hab : L.I.a≤L.I.b)
    (hlen : L.I.b-L.I.a≤L.I.h) (M : ℝ) (hM : 0≤M)
    (himp : ∀ t∈Icc L.I.a L.I.b, ‖∫ u in L.I.a..t,charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
        outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Zh i k u).1 -
          ChaosF.E F.E.f u (F.path L.I.a Zh i u).1‖≤M) :
    ∀ t∈Icc L.I.a L.I.b, ‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤2*L.I.h*M := by
  let g := Tcur F L χ Zh i j
  have hder := current_tcur_impulse_deriv F L χ hχ Zh i j hE hN ha hb hab
  have hG (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : ‖deriv g t‖≤M := by
    rw [(hder t ht).deriv]
    exact himp t ht
  have h0 : g L.I.a=0 := by unfold g Tcur; simp
  intro t ht
  have hnorm := (convex_Icc L.I.a L.I.b).norm_image_sub_le_of_norm_deriv_le
    (fun t ht=>(hder t ht).differentiableAt) hG (left_mem_Icc.mpr hab) ht
  change ‖g t-g L.I.a‖≤M*‖t-L.I.a‖ at hnorm
  rw [h0,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hnorm
  have hhh : 0≤L.I.h := (sub_nonneg.mpr hab).trans hlen
  have hh : t-L.I.a≤L.I.h := (sub_le_sub_right ht.2 _).trans hlen
  calc
    _ ≤ M*(t-L.I.a)+L.I.h*M := add_le_add hnorm (mul_le_mul_of_nonneg_left (hG t ht) hhh)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh hM]

end ChaosF.Proofs
