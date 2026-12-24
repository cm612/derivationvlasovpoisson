module
public import ChaosF.Section6.Proofs.GuardImpulse

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem guard_gamma_from_impulse {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (B : ℝ) (hB : 0 ≤ B)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (himp : ∀ t ∈ Icc s F.θ, scTau N*‖(F.corr s Z i j t).2‖ ≤ scRf N*B) :
    F.gam s Z i j ≤ 2*B := by
  have hp := h.env.data.pad_pos
  have hder (t : ℝ) (ht : t ∈ Icc s F.θ) :=
    (cap_corr_deriv s Z P Bs T pad Cf cf h i j t ⟨by linarith [h.ok.start,h.mem.1,ht.1],by linarith [h.ok.stop,ht.2]⟩).1
  have hvel (t : ℝ) (ht : t ∈ Icc s F.θ) : ‖(F.corr s Z i j t).2‖ ≤ scRf N*B/scTau N :=
    (le_div_iff₀ hτ).mpr (by simpa [mul_comm] using himp t ht)
  have hpos (t : ℝ) (ht : t ∈ Icc s F.θ) : ‖(F.corr s Z i j t).1‖ ≤ scRf N*B := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => (F.corr s Z i j u).1) (f' := fun u => (F.corr s Z i j u).2)
      (s := Icc s F.θ) (fun u hu => (hder u hu).hasDerivWithinAt) hvel (convex_Icc s F.θ) ⟨le_rfl,h.mem.2⟩ ht
    rw [show (F.corr s Z i j s).1=0 by simp [Pred.corr],sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmv
    have hlen : t-s ≤ scTau N := by linarith [h.mem.1,h.ok.length,ht.2]
    exact hmv.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by field_simp))
  unfold Pred.gam
  have hs : sSup ((fun t => ‖(F.corr s Z i j t).1‖ + scTau N*‖(F.corr s Z i j t).2‖) '' Icc s F.θ) ≤ scRf N*(2*B) := by
    have hne : (Icc s F.θ).Nonempty := ⟨s,le_rfl,h.mem.2⟩
    apply csSup_le (Set.image_nonempty.mpr hne)
    rintro _ ⟨t,ht,rfl⟩
    linarith [hpos t ht,himp t ht]
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hR.le)).trans_eq (by field_simp)

theorem guard_partial_impulse {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf A Λ : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hξ : ∀ l, ‖ξ l‖ ≤ 1) (S : Finset (Fin N))
    (hS : F.Coarse s Zh A Λ S) (i j : Fin N) (hi : i ∈ S)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    scTau N*‖(F.corr s (shift Zh ξ) i j t).2‖ ≤  scRf N*gz (-3) N +
      4*max 0 (Bs 0)*(∑ k ∈ (Finset.univ.erase i).erase j,F.Cw s Zh (Icc F.α F.θ) i k)
      +500*max 0 (Bs 1)*scRf N*(∑ k ∈ (Finset.univ.erase i).erase j,F.Bw s Zh (Icc F.α F.θ) i k)
      +2*Cf*scRf N*scTau N^2 := by
  let U := (Finset.univ.erase i).erase j
  let ψ := fun k u => F.Psi N (F.rel s Zh i k u).1 (F.rel s Zh i k F.α).2
  let near := fun u => charge N • ∑ k ∈ U,ψ k u • F.KR (F.rel s Zh i k u).1
  let far := fun u => charge N • ∑ k ∈ U,(1-ψ k u) • F.KR (F.rel s Zh i k u).1 - E F.E.f u (F.path s Zh i u).1
  let diff := fun u => F.acc s (shift Zh ξ) i j u-F.acc s Zh i j u
  have hsα : s ∈ Icc F.α F.θ := h.mem
  have hsub : uIcc s t ⊆ Icc F.α F.θ := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc h.mem.1 ht.2
  have hsub' : uIcc s t ⊆ Ioo (-pad/2) (F.E.T+pad/2) := by
    intro u hu
    have hu' := hsub hu
    exact ⟨by linarith [h.ok.start,hu'.1,h.env.data.pad_pos],by linarith [h.ok.stop,hu'.2,h.env.data.pad_pos]⟩
  have hA : IntervalIntegrable (F.acc s Zh i j) volume s t :=
    ((cap_acc_cont s Zh P Bs T pad Cf cf h i j).mono hsub').intervalIntegrable
  have hA' : IntervalIntegrable (F.acc s (shift Zh ξ) i j) volume s t :=
    ((cap_acc_cont s (shift Zh ξ) P Bs T pad Cf cf h i j).mono hsub').intervalIntegrable
  have hdiff : IntervalIntegrable diff volume s t := hA'.sub hA
  have hrel (k : Fin N) := guard_rel_cont s Zh P Bs T pad Cf cf h i k
  have hn (k : Fin N) : ContinuousOn (ψ k) (Icc F.α F.θ) := by
    let x := fun u => (F.rel s Zh i k u).1
    let v := (F.rel s Zh i k F.α).2
    have hx : ContinuousOn x (Icc F.α F.θ) := (hrel k).fst
    have hφ1 := hP.φ.smooth.continuous.comp_continuousOn (hx.norm.div_const (scYf N))
    have hφ2 := hP.φ.smooth.continuous.comp_continuousOn (hx.norm.div_const (scYv N))
    change ContinuousOn (fun u => F.P.φ (‖x u‖/scYf N)+(1-F.P.φ (‖x u‖/scYf N))*F.P.φ (‖x u‖/scYv N)*F.P.φ (‖v‖/scUv N)) _
    exact hφ1.add (((continuousOn_const.sub hφ1).mul hφ2).mul continuousOn_const)
  have hnear : IntervalIntegrable near volume s t := by
    have hnc : ContinuousOn near (Icc F.α F.θ) := by
      unfold near
      exact (show ContinuousOn (fun _ : ℝ => charge N) (Icc F.α F.θ) from continuousOn_const).smul
        (continuousOn_finsetSum _ fun k _ => (hn k).smul (h.ok.trunc.smooth.continuous.comp_continuousOn (hrel k).fst))
    exact (hnc.mono hsub).intervalIntegrable
  have hsplit (u : ℝ) : F.acc s Zh i j u=far u+near u := by
    unfold Pred.acc far near
    rw [sub_add_eq_add_sub,←smul_add,←Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    rw [←add_smul,sub_add_cancel]
    simp
  have hfar : IntervalIntegrable far volume s t := by
    have he : far = fun u => F.acc s Zh i j u-near u := funext fun u => by rw [hsplit u,add_sub_cancel_right]
    rw [he]
    exact hA.sub hnear
  have heq : (∫ u in s..t, F.acc s (shift Zh ξ) i j u) =
      (∫ u in s..t, far u)+(∫ u in s..t, near u)+(∫ u in s..t,diff u) := by
    rw [←intervalIntegral.integral_add hfar hnear,←intervalIntegral.integral_add (hfar.add hnear) hdiff]
    apply intervalIntegral.integral_congr
    intro u hu
    change F.acc s (shift Zh ξ) i j u = far u+near u+diff u
    rw [←hsplit]
    unfold diff
    abel
  have hfar' := hS.disp i hi j s hsα t ⟨h.mem.1.trans ht.1,ht.2⟩ ht.1
  have hnear' := guard_near_integral s Zh P Bs T pad Cf cf h hP i j hR hτ hf hy hu t ht
  have hdiff' := guard_shift_acc_integral s Zh ξ P Bs T pad Cf cf h hexp hξ i j hR hτ t ht
  change scTau N*‖∫ u in s..t,F.acc s (shift Zh ξ) i j u‖ ≤ _
  rw [heq]
  have hh := norm_add_le (∫ u in s..t,far u) (∫ u in s..t,near u)
  have hj := norm_add_le ((∫ u in s..t,far u)+(∫ u in s..t,near u)) (∫ u in s..t,diff u)
  refine (mul_le_mul_of_nonneg_left (hj.trans (add_le_add hh (le_refl _))) hτ.le).trans ?_
  change scTau N*‖∫ u in s..t,far u‖ ≤ _ at hfar'
  change scTau N*‖∫ u in s..t,near u‖ ≤ _ at hnear'
  change scTau N*‖∫ u in s..t,diff u‖ ≤ _ at hdiff'
  nlinarith only [hfar',hnear',hdiff']

end ChaosF.Proofs
