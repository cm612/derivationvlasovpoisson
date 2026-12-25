module
public import ChaosF.Section5.Proofs.NoncentralScalar
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

noncomputable def ncClip {V : Type} [NormedAddCommGroup V] (ell ts : ℝ) (x : V) : V×ℝ :=
  if ‖x‖≤max ell ts then (x,0) else (0,ell)

/-- Either every impulse is unclipped, or the nonnegative discarded
coordinate is at least one shell length. -/
theorem nc_clip_dichotomy {ι V : Type} [NormedAddCommGroup V] (J : Finset ι)
    (a : ι→V) (ell ts : ℝ) (hell : 0<ell) :
    let c := ∑ k∈J,ncClip ell ts (a k)
    (c=(∑ k∈J,a k,0)) ∨ ell≤‖c‖ := by
  intro c
  by_cases h : ∀ k∈J,‖a k‖≤max ell ts
  · left
    have he : c=∑ k∈J,(a k,0) := sum_congr rfl fun k hk=>if_pos (h k hk)
    rw [he]
    exact (map_sum (AddMonoidHom.inl V ℝ) a J).symm
  · right
    push_neg at h
    obtain ⟨k,hk,hbig⟩ := h
    have hs : c.2=∑ j∈J,(ncClip ell ts (a j)).2 := by
      simpa only [AddMonoidHom.snd_apply] using map_sum (AddMonoidHom.snd V ℝ) (fun j=>ncClip ell ts (a j)) J
    have hn (j : ι) : 0≤(ncClip ell ts (a j)).2 := by unfold ncClip; split <;> simp [hell.le]
    have hb : (ncClip ell ts (a k)).2=ell := by unfold ncClip; rw [if_neg (not_le.mpr hbig)]
    have hcs : ell≤c.2 := by
      rw [hs]
      exact hb.symm.le.trans (single_le_sum (fun j _=>hn j) hk)
    exact hcs.trans ((le_abs_self c.2).trans (by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_right _ _))

/-- Positive clipped square estimate for an arbitrary backward
displacement bounded by the untruncated row and nonnegative error. -/
theorem nc_clip_min_square {ι V : Type} [NormedAddCommGroup V] (J : Finset ι)
    (a : ι→V) (e : V) (ell ts B R : ℝ) (hell : 0<ell) (hB : 1≤B) (hR : 0≤R)
    (he : ‖e‖≤B*(‖∑ k∈J,a k‖+R)) :
    let c := ∑ k∈J,ncClip ell ts (a k)
    min 1 ((‖e‖/ell)^2)≤2*B^2*(ncF0 (‖c‖/ell)+R/ell) := by
  intro c
  apply nc_min_square B (‖e‖/ell) (‖c‖/ell) (R/ell) hB (by positivity) (by positivity) (by positivity)
  rcases nc_clip_dichotomy J a ell ts hell with hc|hc
  · right
    change c=(∑ k∈J,a k,0) at hc
    have heq : ‖c‖=‖∑ k∈J,a k‖ := by rw [hc,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    rw [heq]
    have h := div_le_div_of_nonneg_right he hell.le
    nlinarith only [h,show B*(‖∑ k∈J,a k‖+R)/ell=B*(‖∑ k∈J,a k‖/ell+R/ell) by ring]
  · exact Or.inl ((one_le_div hell).mpr hc)

/-- Forward replacement of a small displacement by the first
component of its clipped coefficient costs the nonnegative error
or twice the positive majorant. -/
theorem nc_clip_small_error {ι V : Type} [NormedAddCommGroup V] (J : Finset ι)
    (a : ι→V) (e : V) (ell ts R : ℝ) (hell : 0<ell) (hR : 0≤R)
    (he : ‖e-∑ k∈J,a k‖≤R) (hes : ‖e‖≤ell) :
    let c := ∑ k∈J,ncClip ell ts (a k)
    ‖e-c.1‖/ell≤R/ell+2*ncF0 (‖c‖/ell) := by
  intro c
  rcases nc_clip_dichotomy J a ell ts hell with hc|hc
  · change c=(∑ k∈J,a k,0) at hc
    have hcn : 0≤ncF0 (‖c‖/ell) := by unfold ncF0; positivity
    exact (div_le_div_of_nonneg_right (by simpa only [hc] using he) hell.le).trans (by linarith)
  · have hc1 : 1≤‖c‖/ell := (one_le_div hell).mpr hc
    have hproj : ‖c.1‖≤‖c‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h := div_le_div_of_nonneg_right ((norm_sub_le e c.1).trans (add_le_add hes hproj)) hell.le
    unfold ncF0
    rw [min_eq_right hc1,mul_one]
    have heq : (ell+‖c‖)/ell=1+‖c‖/ell := by rw [add_div,div_self hell.ne']
    rw [heq] at h
    linarith [show 0≤R/ell by positivity]

end ChaosF.Proofs
