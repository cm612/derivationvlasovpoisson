module
public import ChaosF.Section4.Proofs.RegularBlockSlot
public import ChaosF.Section4.Proofs.RegularStepPosition
public import ChaosF.Section3.RegularDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem regular_entry_after {N : ℕ} (D : S3.Block N) (H : S3.Entries N) (i : Fin N)
    (hi : i∉H.before D H.len) : H.entry D i=D.tf+1 := by
  classical
  have ho : i∉D.O := by
    intro hh
    exact hi (mem_union_left _ hh)
  have hgrp (n : ℕ) (hn : n<H.len) : i∉D.grp (H.rep n) := by
    intro hh
    exact hi (mem_union_right _ (mem_biUnion.mpr ⟨n,by simpa using hn,hh⟩))
  unfold S3.Entries.entry
  rw [if_neg ho]
  have heq : {D.tf+1}∪{t : ℝ | ∃ n<H.len,i∈D.grp (H.rep n) ∧ t=H.time n}={D.tf+1} := by
    ext t; simp only [mem_union,mem_singleton_iff,mem_setOf_eq]
    exact ⟨fun h=>h.elim id (fun ⟨n,hn,hj,_⟩=>(hgrp n hn hj).elim),Or.inl⟩
  rw [heq,csInf_singleton]

theorem regular_run_velocity {N : ℕ} (E : Env) (Z : ℝ → Config N) (R : Run N) (te : ℝ)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (r : RunConst) (hRun : R.Valid E Z te pad Cf cf r)
    (hN : 2≤N) (j : ℕ) (hj : j<nSteps (innerLen E.T N) te)
    (hlen : 0 < innerLen E.T N) (hB : 0<blockLen E.T N)
    (hparts : blockLen E.T N=(↑(nOuter E.T N*nInner E.T N):ℝ)*innerLen E.T N)
    (ht : (R.inner E Z te j).InTime E.T) :
    let I := R.inner E Z te j
    ∀ i, i∉I.J → ∀ u∈Icc I.a I.b,∀ v∈Icc I.a I.b,
      ‖(Z u i).2-(Z v i).2‖≤8*scds N+Cf*I.h := by
  classical
  intro I i hi u hu v hv
  let l := ⌊startOf (innerLen E.T N) j/blockLen E.T N⌋₊
  obtain ⟨hl,hslot⟩ := regular_block_slot E.T N te j hlen hB hparts hj
  let D := R.block E Z te l
  let H := R.H l
  obtain ⟨hReady,hHist,_,_,hReg⟩ := hRun l hl
  have hentry : H.entry D i=D.tf+1 := regular_entry_after D H i hi
  have hu' : u-D.t₀∈Icc 0 D.tf := hslot u hu
  have hv' : v-D.t₀∈Icc 0 D.tf := hslot v hv
  have hguard : S3.guard N (D.kind i)≤4*scds N := by
    have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hP : S3.eD S3.EStar≤S3.eds := by norm_num [S3.eD,S3.ed0,S3.eP,S3.EStar,S3.eds,eta]
    have hM : S3.eD S3.aStar≤S3.eds := by norm_num [S3.eD,S3.ed0,S3.eP,S3.aStar,S3.eds,eta]
    have he : S3.sc S3.eds N=scds N := by unfold S3.sc S3.eds scds powScale; congr 1; norm_num [eta]
    rw [←he]
    cases D.kind i with
    | primary => exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hP) (by norm_num)
    | medium => exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hM) (by norm_num)
    | secondary => exact le_mul_of_one_le_left (by unfold S3.guard S3.sc; positivity) (by norm_num)
  have h1 := hReg.velocity (u-D.t₀) hu' i (by rw [hentry]; linarith [hu'.2])
  have h2 := hReg.velocity (v-D.t₀) hv' i (by rw [hentry]; linarith [hv'.2])
  have hγ (t : ℝ) : D.γ (t-D.t₀) i=Z t i := by
    change Z (D.t₀+(t-D.t₀)) i=Z t i
    rw [show D.t₀+(t-D.t₀)=t by ring]
  have hbar (t : ℝ) : D.bar (t-D.t₀) i=E.φ t D.t₀ (Z D.t₀ i) := by
    unfold S3.Block.bar S3.ref
    change E.φ (D.t₀+(t-D.t₀)) D.t₀ (Z (D.t₀+0) i)=_
    rw [show D.t₀+(t-D.t₀)=t by ring,add_zero]
  rw [hγ,hbar] at h1 h2
  have hwin := miss_padded hE ht
  have ht₀ : D.t₀∈paddedWindow E.T pad := by
    have hstart : 0≤D.t₀ := by unfold D Run.block startOf; positivity
    have hle : D.t₀≤u := by linarith [hu'.1]
    exact ⟨by linarith [hE.data.pad_pos],by linarith [hu.2,ht.stop,hE.data.pad_pos]⟩
  let w := E.φ v D.t₀ (Z D.t₀ i)
  have heq : E.φ u v w=E.φ u D.t₀ (Z D.t₀ i) := hE.flow.comp u (hwin hu) v (hwin hv) D.t₀ ht₀ _
  have ha : v∈Icc I.a (I.a+(I.b-I.a)) := by simpa using hv
  have hb : u∈Icc I.a (I.a+(I.b-I.a)) := by simpa using hu
  have hwin' : Icc I.a (I.a+(I.b-I.a))⊆paddedWindow E.T pad := by simpa using hwin
  have hvel := coarse_abs_velocity_drift hE.data hE.flow ha hwin' w u hb
  rw [heq] at hvel
  have hZeq : (Z u i).2-(Z v i).2=((Z u i).2-(E.φ u D.t₀ (Z D.t₀ i)).2)+
    ((E.φ u D.t₀ (Z D.t₀ i)).2-(E.φ v D.t₀ (Z D.t₀ i)).2)-((Z v i).2-(E.φ v D.t₀ (Z D.t₀ i)).2) := by abel
  rw [hZeq]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith [h1.trans hguard,h2.trans hguard,hvel.trans (mul_le_mul_of_nonneg_left ht.length hE.data.C_pos.le)]
end ChaosF.Proofs
