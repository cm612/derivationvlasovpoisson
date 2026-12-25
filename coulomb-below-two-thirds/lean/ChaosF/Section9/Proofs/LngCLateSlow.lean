module

public import ChaosF.Section9.Proofs.LngCLatePrior
public import ChaosF.Section9.Proofs.LngALateMeet

/-! # Which slow contacts give launch witnesses (L10718–10768) -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ} {P : Pm} {D : Block N} {H : Entries N}

theorem lngC_late_slow (hr : D.tf ≤ 2 * sc xT N) (hm : lngA_LateMeet P D H) :
    lngC_LateSlow P D H := by
  intro l j hl hj
  obtain ⟨ho,hs,v,hv,he,ha⟩ := hl
  have contact {u : ℝ} (hu : u ∈ Ico 0 (att D H (sc xDd N) l))
      (hc : j ∉ cur D H u) (hd : D.r u l j ≤ sc xb N) (hw : D.w u l j ≤ 2 * sc xVd N)
      (a : ℝ) (ha' : a ∈ Icc xDd xf)
      (h : ∀ i ∈ ({l,j} : Set (Fin N)), a=xf ∨ (¬Sec D i ∧ (xD≤a ∨ u≤att D H (sc a N) i))) :
      Meets D (P.Lv N * sc (xT+a) N) (P.Lv N * sc xVd N) l j := by
    have huv := (hu.2.trans ha).le
    have ht : u ∈ Icc 0 D.tf := ⟨hu.1,huv.trans hv.2⟩
    have hj' : j ∉ D.O := fun h => hc (Finset.mem_union_left _ h)
    have hj'' : u < entry D H j := lt_of_not_ge fun h => hc ((lngB_mem_cur D H j ht).mpr h)
    obtain ⟨hp,_,hq⟩ := hm.contact u ht l j ho hj' (huv.trans he) hj''.le hd a ha' h
    exact ⟨u,⟨ht.1,ht.2.trans hr⟩,hp,hq _ le_rfl hw⟩
  obtain ⟨u,hu,hc,hd,hw⟩ := hj.2
  have hf := contact hu hc hd hw xf (by norm_num [mem_Icc,xDd,xf,eta]) (fun _ _ => Or.inl rfl)
  refine ⟨fun h => hc (Finset.mem_union_left _ h),hf,?_⟩
  intro hj'
  refine ⟨⟨hj,contact hu hc hd hw xD (by norm_num [mem_Icc,xDd,xD,xf,eta]) ?_,hf⟩,?_⟩
  · intro i hi
    simp only [mem_insert_iff,mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact Or.inr ⟨hs,Or.inl le_rfl⟩
    · exact Or.inr ⟨hj',Or.inl le_rfl⟩
  rintro ⟨s,hst,hsc,hsd,hsw,hsj⟩
  refine contact hst hsc hsd hsw xDd (by norm_num [mem_Icc,xDd,xf,eta]) ?_
  intro i hi
  simp only [mem_insert_iff,mem_singleton_iff] at hi
  rcases hi with rfl | rfl
  · exact Or.inr ⟨hs,Or.inr hst.2.le⟩
  · exact Or.inr ⟨hj',Or.inr hsj⟩

end ChaosF.Proofs
