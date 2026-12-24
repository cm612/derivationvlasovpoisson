module
public import ChaosF.Section6.Proofs.ProbeNearIdentity
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

def probeTimeSet {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) : Set ℝ :=
  {t ∈ Icc s F.θ | ‖(F.rel s Z i j t).1‖ ≤ 7*scRf N}

theorem probe_time_meas {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    MeasurableSet (probeTimeSet (F := F) s Z i j) := by
  have hm := ((xv_rel_meas s i j P Bs T pad Cf cf h).comp ((show Measurable (fun _ : ℝ => Z) from measurable_const).prodMk measurable_id)).fst.norm
  have he : probeTimeSet (F := F) s Z i j = Icc s F.θ ∩ {t : ℝ | ‖(xvRel (F := F) s i j (Z,t)).1‖ ≤ 7*scRf N} := by
    ext t
    constructor
    · rintro ⟨ht,hd⟩
      refine ⟨ht,?_⟩
      change ‖(xvRel (F := F) s i j (Z,t)).1‖ ≤ _
      rwa [xv_rel_eq s i j (Z,t) ⟨h.ok.start.trans (h.mem.1.trans ht.1),ht.2.trans h.ok.stop⟩]
    · rintro ⟨ht,hd⟩
      refine ⟨ht,?_⟩
      change ‖(xvRel (F := F) s i j (Z,t)).1‖ ≤ _ at hd
      rwa [xv_rel_eq s i j (Z,t) ⟨h.ok.start.trans (h.mem.1.trans ht.1),ht.2.trans h.ok.stop⟩] at hd
  rw [he]
  exact measurableSet_Icc.inter (measurableSet_le hm measurable_const)

theorem probe_time_support {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hκ : 0 ≤ κ) (hz : z ≤ scRho N) (hκρ : κ*scRho N ≤ scRf N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1) (i j : Fin N) :
    {t ∈ Icc s F.θ | ‖(F.dz s (shift Zh ξ) i j t).1‖ ≤ κ*z}⊆probeTimeSet (F := F) s Zh i j := by
  intro t ht
  obtain ⟨ht,hd⟩ := ht
  refine ⟨ht,?_⟩
  have hh := (cap_pred_rel_errors s (shift Zh ξ) P Bs T pad Cf cf h i j t ht).1
  have hshift := (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j t ⟨h.mem.1.trans ht.1,ht.2⟩)
  change ‖(F.rel s (shift Zh ξ) i j t).1-(F.rel s Zh i j t).1‖ ≤ _ at hshift
  have h1 := norm_sub_le (F.dz s (shift Zh ξ) i j t).1 ((F.dz s (shift Zh ξ) i j t).1-(F.rel s (shift Zh ξ) i j t).1)
  rw [sub_sub_cancel] at h1
  have h2 := norm_sub_le (F.rel s (shift Zh ξ) i j t).1 ((F.rel s (shift Zh ξ) i j t).1-(F.rel s Zh i j t).1)
  rw [sub_sub_cancel] at h2
  linarith [mul_le_mul_of_nonneg_left hz hκ]

theorem probe_time_bound {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N)
    (hsmall : 2*Cf*scTau N ≤ scBf N/4)
    (hfast : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖) :
    volume (probeTimeSet (F := F) s Zh i j) ≤ ENNReal.ofReal (56*scRf N/‖(F.rel s Zh i j F.α).2‖) := by
  let v := (F.rel s Zh i j F.α).2
  let w := ‖v‖
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hw : 0 < w := (half_pos hb).trans_le hfast
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  let e := w⁻¹ • v
  have he : ‖e‖=1 := by unfold e; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]; exact inv_mul_cancel₀ hw.ne'
  have hev : inner ℝ e v=w := by unfold e; rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; change w⁻¹*w^2=w; field_simp
  let g := fun t => inner ℝ e (F.rel s Zh i j t).1
  let g' := fun t => inner ℝ e (F.rel s Zh i j t).2
  have hp := h.env.data.pad_pos
  have hwin (u : ℝ) (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,hu.1],by linarith [h.ok.stop,hu.2]⟩
  have hder (t : ℝ) (ht : t ∈ Icc F.α F.θ) : HasDerivAt g (g' t) t := by
    have hd := ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s (hwin s h.mem) t (hwin t ht) (Zh i))).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (h.env.flow.deriv s (hwin s h.mem) t (hwin t ht) (Zh j)))
    exact (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t hd
  have hmono (t : ℝ) (ht : t ∈ Icc F.α F.θ) : w/2 ≤ g' t := by
    have hv := cap_rel_vel_bound s Zh P Bs T pad Cf cf h i j t ht
    have hh : ‖(F.rel s Zh i j t).2-v‖ ≤ w/2 := hv.trans (by linarith)
    have hi := abs_real_inner_le_norm e ((F.rel s Zh i j t).2-v)
    rw [he,one_mul,inner_sub_right,hev] at hi
    change w/2 ≤ inner ℝ e (F.rel s Zh i j t).2
    linarith [(abs_le.mp (hi.trans hh)).1]
  have hm : MonotoneOn (fun t => g t-(w/2)*t) (Icc F.α F.θ) := by
    have hder' (t : ℝ) (ht : t ∈ Icc F.α F.θ) : HasDerivAt (fun u => g u-(w/2)*u) (g' t-w/2) t := by
      have hh := (hder t ht).sub ((hasDerivAt_id t).const_mul (w/2))
      change HasDerivAt (fun u => g u-(w/2)*u) _ t at hh
      simpa using hh
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hder' t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (hder' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder' t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hmono t (interior_subset ht))
  let S := probeTimeSet (F := F) s Zh i j
  have hS (t : ℝ) (ht : t ∈ S) : t ∈ Icc F.α F.θ ∧ |g t| ≤ 7*scRf N := by
    obtain ⟨ht,hd⟩ := ht
    have hh := abs_real_inner_le_norm e (F.rel s Zh i j t).1
    rw [he,one_mul] at hh
    exact ⟨⟨h.mem.1.trans ht.1,ht.2⟩,hh.trans hd⟩
  have hdiam (t u : ℝ) (ht : t ∈ S) (hu : u ∈ S) : |t-u| ≤ 28*scRf N/w := by
    obtain ⟨ht',htg⟩ := hS t ht
    obtain ⟨hu',hug⟩ := hS u hu
    by_cases hle : u ≤ t
    · have hh := hm hu' ht' hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      apply (le_div_iff₀ hw).mpr
      nlinarith [(abs_le.mp htg).2,(abs_le.mp hug).1]
    · have hle' := le_of_not_ge hle
      have hh := hm ht' hu' hle'
      rw [abs_of_nonpos (sub_nonpos.mpr hle'),neg_sub]
      apply (le_div_iff₀ hw).mpr
      nlinarith [(abs_le.mp hug).2,(abs_le.mp htg).1]
  change volume S ≤ _
  by_cases hSne : S.Nonempty
  · obtain ⟨t₀,ht₀⟩ := hSne
    have hsub : S⊆Icc (t₀-28*scRf N/w) (t₀+28*scRf N/w) := by
      intro t ht
      obtain ⟨h1,h2⟩ := abs_le.mp (hdiam t t₀ ht ht₀)
      exact ⟨by linarith,by linarith⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    change t₀ + 28*scRf N/w - (t₀ - 28*scRf N/w) ≤ 56*scRf N/w
    ring_nf
    exact le_rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne,measure_empty]
    exact zero_le
end ChaosF.Proofs
