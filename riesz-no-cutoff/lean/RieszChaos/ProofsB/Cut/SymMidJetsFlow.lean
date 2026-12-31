module

public import RieszChaos.ProofsB.Cut.SymMidJetsPoint
public import RieszChaos.ProofsB.Cut.SymMidJetsMean
public import RieszChaos.ProofsB.Cut.SymbolFlow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set Filter MeasureTheory
open scoped InnerProductSpace

private theorem cut_sym_flow_proj_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Y → E} {m k : ℕ} (hG : ContDiff ℝ m G) (hk : k ≤ m)
    (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1) (q : X) :
    ‖iteratedFDeriv ℝ k (G ∘ L) q‖ ≤ ‖iteratedFDeriv ℝ k G (L q)‖ := by
  rw [L.iteratedFDeriv_comp_right hG q (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg L) hL (n := k)
  exact mul_le_of_le_one_right (norm_nonneg _) hprod

set_option maxHeartbeats 760000 in
theorem cut_sym_shell_flow_jets (D : CutTrial) (R : ℕ→ℝ) (h : cut_sym_data D R)
    {η : ℝ} (hη : 0<η) :
    ∃ B ≥ 0,∀ᶠ N : ℕ in atTop,∀ r : ℝ,0<r→∀ s∈Icc 0 D.T,∀ u∈Icc (0:ℝ) 1,∀ x y : Pos,
      let a := fun q : Pos×Pos=>D.flow.Φ (s+u) s (x,q.1)
      let b := fun q : Pos×Pos=>D.flow.Φ (s+u) s (y,q.2)
      let K := fun q=>cut_sym_Q D R N r (s+u) (a q) (b q)
      ContDiff ℝ 3 K ∧ ∀ k ≤ 3,∀ q,
        ‖iteratedFDeriv ℝ k K q‖≤(B*(N:ℝ)^η)*((r+u)/r)^k*
          (r^(-(2:ℝ))*(if ‖(a q).1-(b q).1‖≤2*r then 1 else 0)+r^(3-2:ℝ)) := by
  have hα : IsRieszExponent 2 := ⟨by norm_num,by norm_num⟩
  obtain ⟨hflow,C,hC,HC⟩ := cut_symbol_flow_jets hα h.base h.poly h.frame
  obtain ⟨F,hF,G,hG,HM⟩ := cut_sym_shell_mean_data D R h
  obtain ⟨J,hJ,HJ⟩ := cut_sym_field_sub_point_jets (E:=Pos×Pos) (α:=2) D.hχ hC hF
  let A := 6*(max 1 C)^3
  let B := J+(2*A*G+F+G)
  have hA : 0≤A := by unfold A; positivity
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [h.slow.2 3 η hη,eventually_ge_atTop (1:ℕ)] with N hnJ hn r hr s hs u hu x y a b K
  have ht : s+u∈profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 hu.2⟩
  have hS : 1≤(N:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hn) hη.le
  let e := mthree_truncated_symbol D.χ (R N) (D.a 0)
  have hec : ContDiff ℝ 3 (e (s+u)) := (mthree_truncated_symbol_smooth h.symb D.hχ (R N) (s+u) ht).of_le (by simp)
  have heb (z : Phase) : ‖e (s+u) z‖≤(N:ℝ)^η := by simpa only [norm_iteratedFDeriv_zero] using hnJ (s+u) ht z 0 (by omega)
  obtain ⟨hInt,hFc,hFj,hGc,hGj,hCB⟩ := HM N (s+u) ht ((N:ℝ)^η) (by positivity) heb r hr
  let L₁ := ContinuousLinearMap.fst ℝ Pos Pos
  let L₂ := ContinuousLinearMap.snd ℝ Pos Pos
  have hL₁ : ‖L₁‖≤1 := ContinuousLinearMap.norm_fst_le ℝ Pos Pos
  have hL₂ : ‖L₂‖≤1 := ContinuousLinearMap.norm_snd_le ℝ Pos Pos
  have hmap (z : Pos) : ContDiff ℝ 3 (fun v=>D.flow.Φ (s+u) s (z,v)) :=
    ((hflow s hs u hu).of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hfull (z : Pos) (L : Pos×Pos→L[ℝ] Pos) (hL : ‖L‖≤1) (q : Pos×Pos)
      (j : ℕ) (hj₁ : 1≤j) (hj₃ : j≤3) :
      ‖iteratedFDeriv ℝ j ((fun v=>D.flow.Φ (s+u) s (z,v)) ∘ L) q‖≤C := by
    refine (cut_sym_flow_proj_bound (hmap z) hj₃ L hL q).trans ?_
    let i := ContinuousLinearMap.inr ℝ Pos Pos
    let T (p : Phase) := D.flow.Φ (s+u) s (p+(z,0))
    have hT : ContDiff ℝ 3 T :=
      ((hflow s hs u hu).of_le (by norm_num)).comp (contDiff_id.add contDiff_const)
    have hi : ‖i‖≤1 := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
    have eq : (fun v=>D.flow.Φ (s+u) s (z,v))=T ∘ i := by
      funext v
      simp [T,i]
    rw [eq]
    refine (cut_sym_flow_proj_bound hT hj₃ i hi (L q)).trans ?_
    unfold T
    rw [iteratedFDeriv_comp_add_right]
    simpa only [i,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using
      (HC s hs u hu j hj₁ hj₃ z (L q)).1
  have hposition (z : Pos) (L : Pos×Pos→L[ℝ] Pos) (hL : ‖L‖≤1) (q : Pos×Pos)
      (j : ℕ) (hj₁ : 1≤j) (hj₃ : j≤3) :
      ‖iteratedFDeriv ℝ j ((fun v=>(D.flow.Φ (s+u) s (z,v)).1) ∘ L) q‖≤C*u :=
    (cut_sym_flow_proj_bound (contDiff_fst.comp (hmap z)) hj₃ L hL q).trans (HC s hs u hu j hj₁ hj₃ z (L q)).2
  let K₀ (q : Pos×Pos) := cut_mark_shell_field 2 D.χ r D.g e (s+u) (a q) (b q)
  have HK₀ (q : Pos×Pos) := HJ D.g e (s+u) ((N:ℝ)^η) (by positivity)
    ⟨hec,fun j hj z=>hnJ (s+u) ht z j hj⟩ (fun r hr=>by
      obtain ⟨_,hFc,hFj,_,_,_⟩ := HM N (s+u) ht ((N:ℝ)^η) (by positivity) heb r hr
      exact ⟨hFc,hFj⟩)
    (fun r hr x=>((HM N (s+u) ht ((N:ℝ)^η) (by positivity) heb r hr).1 x).2.2)
    r u hr hu.1 a b q ((hmap x).comp L₁.contDiff) ((hmap y).comp L₂.contDiff)
    (hfull x L₁ hL₁ q) (hfull y L₂ hL₂ q) (hposition x L₁ hL₁ q) (hposition y L₂ hL₂ q)
  let E := cut_symbol_marginal_field 2 D.χ r D.g e (s+u)
  let P₁ (q : Pos×Pos) := E ((a q).1)
  let P₂ (q : Pos×Pos) := E ((b q).1)
  let c := cut_mark_shell_constant 2 D.χ r D.g e (s+u)
  have hP₁ : ContDiff ℝ 3 P₁ := hGc.comp (contDiff_fst.comp ((hmap x).comp L₁.contDiff))
  have hP₂ : ContDiff ℝ 3 P₂ := hGc.comp (contDiff_fst.comp ((hmap y).comp L₂.contDiff))
  have hPc (z : Pos) (L : Pos×Pos→L[ℝ] Pos) (hL : ‖L‖≤1) (q : Pos×Pos) :
      ∀ k ≤ 3,‖iteratedFDeriv ℝ k (E ∘ ((fun v=>(D.flow.Φ (s+u) s (z,v)).1) ∘ L)) q‖≤A*(G*r^(3-2:ℝ)) := by
    let P := (fun v=>(D.flow.Φ (s+u) s (z,v)).1) ∘ L
    have hPc : ContDiff ℝ 3 P := (contDiff_fst.comp (hmap z)).comp L.contDiff
    have hPd (k : ℕ) (hk : 1≤k) (hk3 : k≤3) : ‖iteratedFDeriv ℝ k P q‖≤C :=
      (hposition z L hL q k hk hk3).trans (mul_le_of_le_one_right hC hu.2)
    have h6 : (Nat.factorial 3:ℝ)=6 := by norm_num [Nat.factorial]
    simpa only [A,h6,one_pow,Real.one_rpow,mul_one] using
      mthree_norm_comp_jets hPc hGc q (r:=1) (L:=1) zero_lt_one zero_le_one
        (by simpa using hPd) (by simpa using fun k hk=>hGj k hk (P q))
  have hK : K=fun q=>K₀ q+P₁ q+P₂ q+c := by
    funext q
    exact cut_mark_shell_eq 2 D.χ r D.g e (s+u) (fun z=>(hInt z).1) (fun z=>(hInt z).2.1) (a q) (b q)
  have hK₀ : ContDiff ℝ 3 K₀ := (HK₀ (0,0)).1
  rw [hK]
  refine ⟨((hK₀.add hP₁).add hP₂).add contDiff_const,fun k hk q=>?_⟩
  have h0 {F : Pos×Pos→ℝ} (hF : ContDiff ℝ 3 F) : ContDiffAt ℝ (k:ℕ) F q :=
    (hF.of_le (by exact_mod_cast hk)).contDiffAt
  rw [fun_iteratedFDeriv_add_apply (h0 ((hK₀.add hP₁).add hP₂)) contDiffAt_const,
      fun_iteratedFDeriv_add_apply (h0 (hK₀.add hP₁)) (h0 hP₂),
      fun_iteratedFDeriv_add_apply (h0 hK₀) (h0 hP₁)]
  have hC₀ : ‖iteratedFDeriv ℝ k (fun _ : Pos×Pos=>c) q‖≤((N:ℝ)^η*F+G)*r^(3-2:ℝ) := by
    by_cases hk0 : k=0
    · rw [hk0,norm_iteratedFDeriv_zero]
      exact hCB
    · rw [iteratedFDeriv_const_of_ne hk0,Pi.zero_apply,norm_zero]
      positivity
  have hL : 1≤(r+u)/r := (le_div_iff₀ hr).mpr (by simpa using le_add_of_nonneg_right (a:=r) hu.1)
  have hq : 1≤((r+u)/r)^k := one_le_pow₀ hL
  let I : ℝ := r^(-(2:ℝ))*(if ‖(a q).1-(b q).1‖≤2*r then 1 else 0)
  have hI : 0≤I := by unfold I; split <;> positivity
  have hd₁ : ‖iteratedFDeriv ℝ k P₁ q‖≤A*(G*r^(3-2:ℝ)) := hPc x L₁ hL₁ q k hk
  have hd₂ : ‖iteratedFDeriv ℝ k P₂ q‖≤A*(G*r^(3-2:ℝ)) := hPc y L₂ hL₂ q k hk
  calc
    _ ≤ J*(N:ℝ)^η*((r+u)/r)^k*(I+r^(3-2:ℝ)) + A*(G*r^(3-2:ℝ))+ A*(G*r^(3-2:ℝ))+
          ((N:ℝ)^η*F+G)*r^(3-2:ℝ) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((HK₀ q).2 k hk) hd₁)) hd₂)) hC₀)
    _ = J*(N:ℝ)^η*((r+u)/r)^k*(I+r^(3-2:ℝ))+
          (2*A*G+(N:ℝ)^η*F+G)*r^(3-2:ℝ) := by ring
    _ ≤ J*(N:ℝ)^η*((r+u)/r)^k*(I+r^(3-2:ℝ))+
          ((2*A*G+F+G)*(N:ℝ)^η)*((r+u)/r)^k*(I+r^(3-2:ℝ)) := by
      have hconst : 2*A*G+(N:ℝ)^η*F+G≤(2*A*G+F+G)*(N:ℝ)^η := by
        nlinarith [mul_nonneg hG (sub_nonneg.mpr hS),mul_nonneg (mul_nonneg hA hG) (sub_nonneg.mpr hS)]
      have hmul : r^(3-2:ℝ)≤((r+u)/r)^k*(I+r^(3-2:ℝ)) :=
        (le_add_of_nonneg_left hI).trans (le_mul_of_one_le_left (by positivity) hq)
      have hbound := mul_le_mul hconst hmul (show 0≤r^(3-2:ℝ) by positivity) (show 0≤(2*A*G+F+G)*(N:ℝ)^η by positivity)
      exact add_le_add le_rfl (hbound.trans_eq (by ring))
    _ = _ := by unfold B; ring

end RieszChaos.ProofsB
