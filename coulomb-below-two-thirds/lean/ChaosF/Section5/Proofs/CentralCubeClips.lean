module
public import ChaosF.Section5.Proofs.CentralDefectMeas
public import ChaosF.Section5.Proofs.CentralRowCross

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem central_clip_psi_isClip {ell tc ts : ℝ} (hell : 0<ell) (hts : 0≤ts) (ht : ts≤tc) (htc : tc≤ell) :
    IsClip ell ts (clipPsi tc) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold clipPsi
    exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (measurable_id.prodMk measurable_const) measurable_const
  · intro u hu; rw [clipPsi,if_pos (hu.trans ht)]
  · intro u; unfold clipPsi; split
    · rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    · simp
  · intro u
    unfold clipPsi
    by_cases h : ‖u‖≤tc
    · rw [if_pos h,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      linarith
    · rw [if_neg h,norm_zero]
      positivity

theorem central_clip_phi_isClip {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {C : ℝ}
    (hC : CentralClipData (theta χ 1) (fun x=>(clipPhi χ 1 x).1) C)
    {ell ts : ℝ} (hell : 0<ell) (hts : 0≤ts) (ht : ts≤ell) : IsClip ell ts (clipPhi χ ell) := by
  have hc : Continuous (fun x : Phase=>chiC χ (ell⁻¹ • x)) :=
    ((hχ.smooth.continuous.comp continuous_fst.norm).mul (hχ.smooth.continuous.comp continuous_snd.norm)).comp (continuous_const_smul _)
  refine ⟨((hc.pow 2).smul continuous_id).measurable.prodMk measurable_const,?_,?_,?_⟩
  · intro u hu
    have hn : ‖ell⁻¹ • u‖≤1 := by rw [central_normal_norm hell]; exact (div_le_one hell).2 (hu.trans ht)
    simp [clipPhi,central_chic_inner hχ _ hn]
  · intro u
    have hr := central_chic_range hχ (ell⁻¹ • u)
    unfold clipPhi
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1 hr.2)
  · intro u
    have hφ := (central_actual_clip_global hC hell u).2.2
    have hbound : ‖(clipPhi χ ell u).1‖/ell≤2 := hφ.trans (by linarith [central_cap_le_one (ell⁻¹ • u)])
    have hh := (div_le_iff₀ hell).mp hbound
    have he : ‖clipPhi χ ell u‖=‖(clipPhi χ ell u).1‖ := by unfold clipPhi; rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    rw [he]
    linarith

theorem central_small_row_threshold {N : ℕ} (a : Fin N→Fin N→Phase) {ell tc ts κ : ℝ} (hell : 0<ell)
    (hts : ts≤tc) (htc0 : 0≤tc) (htc : tc=κ*ell) (i : Fin N)
    (K : ℝ) (hK : 0≤K)
    (hdeg : (((Finset.univ.erase i).filter (fun k=>ts<‖a i k‖)).card:ℝ)≤K) :
    rowU a ell tc i≤K*κ+‖∑ k∈(Finset.univ.erase i).filter (fun k=>‖a i k‖≤ts),a i k‖/ell := by
  classical
  let S : Finset (Fin N) := (Finset.univ.erase i).filter (fun k=>‖a i k‖≤ts)
  let T : Finset (Fin N) := (Finset.univ.erase i).filter (fun k=>‖a i k‖≤tc)
  let J := T\S
  have hST : S⊆T := fun k hk=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.trans hts⟩
  have hsub : J⊆(Finset.univ.erase i).filter (fun k=>ts<‖a i k‖) := by
    intro k hk
    obtain ⟨hkT,hkS⟩ := Finset.mem_sdiff.mp hk
    have hk₁ := (Finset.mem_filter.mp hkT).1
    exact Finset.mem_filter.mpr ⟨hk₁,lt_of_not_ge fun he=>hkS (Finset.mem_filter.mpr ⟨hk₁,he⟩)⟩
  have hcard : (J.card:ℝ)≤K := (by exact_mod_cast Finset.card_le_card hsub: (J.card:ℝ)≤_).trans hdeg
  have hn : ‖∑ k∈J,a i k‖≤K*tc := by
    calc
      _ ≤ ∑ k∈J,‖a i k‖ := norm_sum_le _ _
      _ ≤ ∑ _k∈J,tc := Finset.sum_le_sum fun k hk=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
      _ = (J.card:ℝ)*tc := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard htc0
  have he : (∑ k∈T,a i k)=(∑ k∈J,a i k)+(∑ k∈S,a i k) := (Finset.sum_sdiff hST).symm
  unfold rowU
  rw [central_small_sum a tc i]
  change ‖((∑ k∈T,a i k),(0:ℝ))‖/ell≤_
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),he]
  have h := (norm_add_le (∑ k∈J,a i k) (∑ k∈S,a i k)).trans (add_le_add_left hn ‖∑ k∈S,a i k‖)
  apply (div_le_div_of_nonneg_right h hell.le).trans
  rw [add_div,htc]
  unfold S
  field_simp
  exact le_rfl


end ChaosF.Proofs
