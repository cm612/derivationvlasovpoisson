module

public import RieszChaos.ProofsB.VarSup.LossEncounter
public import RieszChaos.ProofsB.VarSup.ShiftOpen
@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

variable {α T t u : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

private theorem varSup_shift_time_meas {K : ℝ → Phase → Phase → ℝ}
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2)) (u : ℝ) (z z' : Phase) :
    Measurable (fun s => K (u+s) z z') :=
  hm.comp (show Measurable (fun s : ℝ => (u+s,z,z')) from
    (measurable_const.add measurable_id).prodMk measurable_const)

/-- On a nonempty open product set the signed first order term is
smaller than any prescribed constant. This uses a single fast encounter
at the midpoint of the shifted observation interval. -/
theorem varSup_shift_encounter (hf : BaseProfile α T f) (ha : IsRieszExponent α)
    (hΦ : IsVlasovFrame α T f Φ) (hu : u ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hut : u < t) (b : ℝ) :
    let K := fun s => varSupGenerator α T f Φ (u+s)
    ∃ U V : Set Phase, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      ∀ x ∈ U, ∀ z ∈ V,
        (∫ s in Icc 0 (t-u), K s x z) + (∫ s in Icc 0 (t-u), K s z x) < b := by
  intro K
  let τ := (t-u)/2
  let σ := u + τ
  have hs : τ ∈ Ioo 0 (t-u) := ⟨half_pos (sub_pos.mpr hut),half_lt_self (sub_pos.mpr hut)⟩
  have hsT : σ ∈ Ioo 0 T :=
    ⟨add_pos_of_nonneg_of_pos hu.1 hs.1, by unfold σ; linarith [hs.2,ht.2]⟩
  have hσ := Ioo_subset_Icc_self hsT
  obtain ⟨M,hM⟩ := varSup_loss_separation hf hΦ
  obtain ⟨x,v,v',e,κ,hκ,he,hor,hfast,hA⟩ := varSup_loss_velocities hf hσ M
  have hsep := hM σ hσ x v v' e he hor hfast
  let p : Phase := (x,v)
  let q (r : ℝ) : Phase := (x-r • e,v')
  let a := Φ 0 σ p
  let c (r : ℝ) := Φ 0 σ (q r)
  let P (r s : ℝ) := K s a (c r)
  let Q (r s : ℝ) := K s (c r) a
  have hm (z z' : Phase) : Measurable (fun s => K s z z') :=
    varSup_shift_time_meas (K := varSupGenerator α T f Φ) (varSupGenerator_meas hf hΦ ha) u z z'
  obtain ⟨C,hC⟩ := varSup_loss_pair_bound hf ha hΦ hσ
  have hb (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) (s : ℝ) (h : s ∈ Icc 0 (t-u)) :
      |P r s| ≤ C * ((r + |s - τ|) / 2) ^ (-α) ∧
      |Q r s| ≤ C * ((r + |s - τ|) / 2) ^ (-α) := by
    have h' : u+s ∈ Icc 0 T := ⟨add_nonneg hu.1 h.1,by linarith [h.2,ht.2]⟩
    have hd := hsep r hr.1 (u+s) h'
    rw [show s - τ = u+s-σ by unfold σ; ring]
    refine ⟨hC p (q r) r hr.1 hr.2 _ h' hd, hC (q r) p r hr.1 hr.2 _ h' ?_⟩
    rw [norm_sub_rev]
    exact hd
  obtain ⟨r,hr,hrb⟩ := varSup_loss_negative ha.1 hs P Q e (v-v')
    (velocityScore f σ (x,v) - velocityScore f σ (x,v')) he hor (hκ.trans_le hA)
    (fun r => ⟨hm a (c r), hm (c r) a⟩) hb
    (fun w => by
      have hv := varSup_loss_pair_limit hf ha hΦ hsT x v v' e he hor w
      dsimp only [P,Q,K,σ] at hv ⊢
      simpa only [add_assoc] using hv) b
  have hfree (s : ℝ) (h : s ∈ Icc u t) :
      position (Φ s 0 a) ≠ position (Φ s 0 (c r)) := by
    have hs' : s ∈ Icc 0 T := Icc_subset_Icc hu.1 ht.2 h
    have hsub : Icc 0 T ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
    have h0 := hsub (left_mem_Icc.mpr hf.hT.le)
    have hcomp := hΦ.characteristics.composition s (hsub hs') 0 h0 σ (hsub hσ)
    dsimp only [a,c]
    rw [hcomp,hcomp]
    have hd : 0 < (r + |s - σ|) / 2 := half_pos (add_pos_of_pos_of_nonneg hr.1 (abs_nonneg _))
    exact sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (hsep r hr.1 s hs')))
  obtain ⟨U,V,hU,hV,hu,hv,hrect⟩ := varSup_shift_open hf ha hΦ hu ht hut a (c r) hfree b hrb
  exact ⟨U,V,hU,hV,⟨_,hu⟩,⟨_,hv⟩,hrect⟩

end RieszChaos.ProofsB
