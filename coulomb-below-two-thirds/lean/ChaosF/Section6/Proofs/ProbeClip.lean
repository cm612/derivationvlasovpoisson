module
public import ChaosF.Section6.Proofs.ProbeStabilityIntegrals

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem probe_sup_diff {α : Type*} (S : Set α) (hS : S.Nonempty) (f g : α → ℝ) (B : ℝ)
    (hf : BddAbove (f '' S)) (hg : BddAbove (g '' S))
    (h : ∀ x ∈ S, |f x-g x| ≤ B) : |sSup (f '' S)-sSup (g '' S)| ≤ B := by
  apply abs_le.mpr
  constructor
  · have hh : sSup (g '' S) ≤ sSup (f '' S)+B := by
      apply csSup_le (hS.image _)
      rintro _ ⟨x,hx,rfl⟩
      linarith [(abs_le.mp (h x hx)).1,le_csSup hf ⟨x,hx,rfl⟩]
    linarith
  · have hh : sSup (f '' S) ≤ sSup (g '' S)+B := by
      apply csSup_le (hS.image _)
      rintro _ ⟨x,hx,rfl⟩
      linarith [(abs_le.mp (h x hx)).2,le_csSup hg ⟨x,hx,rfl⟩]
    linarith

theorem probe_corr_sup {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    BddAbove ((fun t => ‖(F.corr s Z i j t).1‖+scTau N*‖(F.corr s Z i j t).2‖) '' Icc s F.θ) := by
  have hp := h.env.data.pad_pos
  have hder (t : ℝ) (ht : t ∈ Icc s F.θ) :=
    cap_corr_deriv s Z P Bs T pad Cf cf h i j t ⟨by linarith [h.ok.start,h.mem.1,ht.1],by linarith [h.ok.stop,ht.2]⟩
  have h1 : ContinuousOn (fun t => (F.corr s Z i j t).1) (Icc s F.θ) := fun t ht => (hder t ht).1.continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun t => (F.corr s Z i j t).2) (Icc s F.θ) := fun t ht => (hder t ht).2.continuousAt.continuousWithinAt
  have hv := h1.norm.add ((show ContinuousOn (fun _ : ℝ => scTau N) (Icc s F.θ) from continuousOn_const).mul h2.norm)
  exact (isCompact_Icc.image_of_continuousOn hv).bddAbove

theorem probe_gam_nonneg {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    0 ≤ F.gam s Z i j := by
  unfold Pred.gam
  refine mul_nonneg (inv_nonneg.mpr hR.le) ?_
  have hh := le_csSup (probe_corr_sup s Z P Bs T pad Cf cf h i j)
    (show ‖(F.corr s Z i j s).1‖+scTau N*‖(F.corr s Z i j s).2‖ ∈ 
      (fun t => ‖(F.corr s Z i j t).1‖+scTau N*‖(F.corr s Z i j t).2‖) '' Icc s F.θ from ⟨s,⟨le_rfl,h.mem.2⟩,rfl⟩)
  exact (by positivity : 0 ≤ ‖(F.corr s Z i j s).1‖+scTau N*‖(F.corr s Z i j s).2‖).trans hh

theorem probe_raw_corr_bound {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖(F.corr s Z i j t).1‖ ≤ scRf N*F.gam s Z i j := by
  have hh := le_csSup (probe_corr_sup s Z P Bs T pad Cf cf h i j)
    (show ‖(F.corr s Z i j t).1‖+scTau N*‖(F.corr s Z i j t).2‖ ∈ 
      (fun u => ‖(F.corr s Z i j u).1‖+scTau N*‖(F.corr s Z i j u).2‖) '' Icc s F.θ from ⟨t,ht,rfl⟩)
  have he : scRf N*F.gam s Z i j =
      sSup ((fun u => ‖(F.corr s Z i j u).1‖+scTau N*‖(F.corr s Z i j u).2‖) '' Icc s F.θ) := by
    unfold Pred.gam; rw [←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  rw [he]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ scTau N*‖(F.corr s Z i j t).2‖)).trans hh

theorem probe_gam_diff {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hD : 0 ≤ D) (hD' : D ≤ 2*scRf N) (hZ : ∀ i, ‖Z i-Z' i‖ ≤ D) (i j : Fin N)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    |F.gam s Z i j-F.gam s Z' i j|  ≤  2*D/scRf N*(2916*max 0 (Bs 1)*F.beta s Z' i j+2*Cf*scTau N^2) := by
  let U := D*(2916*max 0 (Bs 1)*F.beta s Z' i j+2*Cf*scTau N^2)
  let f := fun t => ‖(F.corr s Z i j t).1‖+scTau N*‖(F.corr s Z i j t).2‖
  let g := fun t => ‖(F.corr s Z' i j t).1‖+scTau N*‖(F.corr s Z' i j t).2‖
  have hd (t : ℝ) (ht : t ∈ Icc s F.θ) : |f t-g t| ≤ 2*U := by
    have hcorr := probe_corr_diff s Z Z' P Bs T pad Cf cf D h hexp hD hD' hZ i j hR hτ t ht
    have h1 := abs_norm_sub_norm_le (F.corr s Z i j t).1 (F.corr s Z' i j t).1
    have h2 := abs_norm_sub_norm_le (F.corr s Z i j t).2 (F.corr s Z' i j t).2
    unfold f g
    rw [show ‖(F.corr s Z i j t).1‖+scTau N*‖(F.corr s Z i j t).2‖-
      (‖(F.corr s Z' i j t).1‖+scTau N*‖(F.corr s Z' i j t).2‖)=
      (‖(F.corr s Z i j t).1‖-‖(F.corr s Z' i j t).1‖)+scTau N*(‖(F.corr s Z i j t).2‖-‖(F.corr s Z' i j t).2‖) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hτ.le]
    exact (add_le_add (h1.trans hcorr.1) ((mul_le_mul_of_nonneg_left h2 hτ.le).trans hcorr.2)).trans_eq (by unfold U; ring)
  have hh := probe_sup_diff (Icc s F.θ) ⟨s,le_rfl,h.mem.2⟩ f g (2*U)
    (probe_corr_sup s Z P Bs T pad Cf cf h i j) (probe_corr_sup s Z' P Bs T pad Cf cf h i j) hd
  change |(scRf N)⁻¹*sSup (f '' Icc s F.θ)-(scRf N)⁻¹*sSup (g '' Icc s F.θ)| ≤ _
  rw [←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hR.le)).trans_eq (by unfold U; ring)

theorem probe_ratio_diff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : V) (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ‖d⁻¹ • u-e⁻¹ • v‖ ≤ ‖u-v‖/e+(‖u‖/d)*|d-e| /e := by
  have heq : d⁻¹ • u-e⁻¹ • v = e⁻¹ • (u-v)+(d⁻¹-e⁻¹) • u := by
    rw [smul_sub,sub_smul]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),Real.norm_eq_abs]
  have hEq : d⁻¹-e⁻¹=(e-d)/(d*e) := by field_simp
  rw [hEq,abs_div,abs_of_pos (mul_pos hd he),abs_sub_comm]
  field_simp [hd.ne',he.ne']

end ChaosF.Proofs
