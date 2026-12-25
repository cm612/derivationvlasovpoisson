module

public import ChaosF.Section6.Proofs.ProbeTime

@[expose] public section

namespace ChaosF.Proofs

open Set S6
open scoped RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- Projecting onto the initial relative velocity bounds the diameter of
the coarse candidate times. -/
theorem arr_probe_diameter {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N)
    (hsmall : 2 * Cf * scTau N ≤ scBf N / 8)
    (hfast : scBf N / 4 ≤ ‖(F.rel s Zh i j F.α).2‖) :
    ∀ t ∈ probeTimeSet (F := F) s Zh i j, ∀ u ∈ probeTimeSet (F := F) s Zh i j,
      |t - u| ≤ 100 * scRf N / ‖(F.rel s Zh i j F.α).2‖ := by
  let v := (F.rel s Zh i j F.α).2
  let w := ‖v‖
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hw : 0 < w := (div_pos hb (by norm_num)).trans_le hfast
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
  intro t ht u hu
  exact (hdiam t u ht hu).trans
    (div_le_div_of_nonneg_right (by linarith only [hR]) hw.le)

end ChaosF.Proofs
