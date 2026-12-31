module

public import RieszChaos.ProofsB.Cut.SymMidJetsPoint
public import RieszChaos.ProofsB.Cut.SymMidJetsMean
public import RieszChaos.ProofsB.Cut.SymbolFlow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set Filter MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 780000 in
theorem cut_sym_spatial_jets (D : CutTrial) (R : ℕ→ℝ) (h : cut_sym_data D R)
    {C η : ℝ} (hC : 0≤C) (hη : 0<η) :
    ∃ B ≥ 0,∀ᶠ N : ℕ in atTop,∀ r u t : ℝ,0<r→0≤u→u≤2→t∈profileTimeInterval D.T→
      ∀ (a b : Phase→Phase) (q : Phase), ContDiff ℝ 3 a → ContDiff ℝ 3 b →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j a q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j b q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (a y).1) q‖ ≤ C * u) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (b y).1) q‖ ≤ C * u) →
      let K := fun q=>cut_sym_Q D R N r t (a q) (b q)
      ContDiff ℝ 3 K ∧ ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k K q‖≤(B*(N:ℝ)^η)*((r+u)/r)^k*
          (r^(-(2:ℝ))*(if ‖(a q).1-(b q).1‖≤2*r then 1 else 0)+r^(3-2:ℝ)) := by
  obtain ⟨F,hF,G,hG,HM⟩ := cut_sym_shell_mean_data D R h
  obtain ⟨J,hJ,HJ⟩ := cut_sym_field_sub_point_jets (E:=Phase) (α:=2) D.hχ hC hF
  let A := 6*(max 1 (2*C))^3
  let B := J+(2*A*G+F+G)
  have hA : 0≤A := by unfold A; positivity
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [h.slow.2 3 η hη,eventually_ge_atTop (1:ℕ)] with N hnJ hn r u t hr hu hu2 ht a b q ha hb haJ hbJ hxa hxb K
  have hS : 1≤(N:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hn) hη.le
  let e := mthree_truncated_symbol D.χ (R N) (D.a 0)
  have hec : ContDiff ℝ 3 (e t) := (mthree_truncated_symbol_smooth h.symb D.hχ (R N) t ht).of_le (by simp)
  have heb (z : Phase) : ‖e t z‖≤(N:ℝ)^η := by simpa only [norm_iteratedFDeriv_zero] using hnJ t ht z 0 (by omega)
  obtain ⟨hInt,hFc,hFj,hGc,hGj,hCB⟩ := HM N t ht ((N:ℝ)^η) (by positivity) heb r hr
  let K₀ (q : Phase) := cut_mark_shell_field 2 D.χ r D.g e t (a q) (b q)
  have HK₀ := HJ D.g e t ((N:ℝ)^η) (by positivity)
    ⟨hec,fun j hj z=>hnJ t ht z j hj⟩ (fun r hr=>by
      obtain ⟨_,hFc,hFj,_,_,_⟩ := HM N t ht ((N:ℝ)^η) (by positivity) heb r hr
      exact ⟨hFc,hFj⟩)
    (fun r hr x=>((HM N t ht ((N:ℝ)^η) (by positivity) heb r hr).1 x).2.2)
    r u hr hu a b q ha hb haJ hbJ hxa hxb
  let E := cut_symbol_marginal_field 2 D.χ r D.g e t
  let P₁ (q : Phase) := E ((a q).1)
  let P₂ (q : Phase) := E ((b q).1)
  let c := cut_mark_shell_constant 2 D.χ r D.g e t
  have hP₁ : ContDiff ℝ 3 P₁ := hGc.comp (contDiff_fst.comp ha)
  have hP₂ : ContDiff ℝ 3 P₂ := hGc.comp (contDiff_fst.comp hb)
  have hPc (P : Phase→Pos) (hPc : ContDiff ℝ 3 P)
      (hj : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j P q‖ ≤ C * u) :
      ∀ k ≤ 3,‖iteratedFDeriv ℝ k (E ∘ P) q‖≤A*(G*r^(3-2:ℝ)) := by
    have hPd (k : ℕ) (hk : 1≤k) (hk3 : k≤3) : ‖iteratedFDeriv ℝ k P q‖≤2*C :=
      (hj k hk hk3).trans (by nlinarith)
    have h6 : (Nat.factorial 3:ℝ)=6 := by norm_num [Nat.factorial]
    simpa only [A,h6,one_pow,Real.one_rpow,mul_one] using
      mthree_norm_comp_jets hPc hGc q (r:=1) (L:=1) zero_lt_one zero_le_one
        (by simpa using hPd) (by simpa using fun k hk=>hGj k hk (P q))
  have hK : K=fun q=>K₀ q+P₁ q+P₂ q+c := by
    funext q
    exact cut_mark_shell_eq 2 D.χ r D.g e t (fun z=>(hInt z).1) (fun z=>(hInt z).2.1) (a q) (b q)
  have hK₀ : ContDiff ℝ 3 K₀ := HK₀.1
  rw [hK]
  refine ⟨((hK₀.add hP₁).add hP₂).add contDiff_const,fun k hk=>?_⟩
  have h0 {F : Phase→ℝ} (hF : ContDiff ℝ 3 F) : ContDiffAt ℝ (k:ℕ) F q :=
    (hF.of_le (by exact_mod_cast hk)).contDiffAt
  rw [fun_iteratedFDeriv_add_apply (h0 ((hK₀.add hP₁).add hP₂)) contDiffAt_const,
      fun_iteratedFDeriv_add_apply (h0 (hK₀.add hP₁)) (h0 hP₂),
      fun_iteratedFDeriv_add_apply (h0 hK₀) (h0 hP₁)]
  have hC₀ : ‖iteratedFDeriv ℝ k (fun _ : Phase=>c) q‖≤((N:ℝ)^η*F+G)*r^(3-2:ℝ) := by
    by_cases hk0 : k=0
    · rw [hk0,norm_iteratedFDeriv_zero]
      exact hCB
    · rw [iteratedFDeriv_const_of_ne hk0,Pi.zero_apply,norm_zero]
      positivity
  have hL : 1≤(r+u)/r := (le_div_iff₀ hr).mpr (by simpa using le_add_of_nonneg_right (a:=r) hu)
  have hq : 1≤((r+u)/r)^k := one_le_pow₀ hL
  let I : ℝ := r^(-(2:ℝ))*(if ‖(a q).1-(b q).1‖≤2*r then 1 else 0)
  have hI : 0≤I := by unfold I; split <;> positivity
  have hd₁ : ‖iteratedFDeriv ℝ k P₁ q‖≤A*(G*r^(3-2:ℝ)) := hPc _ (contDiff_fst.comp ha) hxa k hk
  have hd₂ : ‖iteratedFDeriv ℝ k P₂ q‖≤A*(G*r^(3-2:ℝ)) := hPc _ (contDiff_fst.comp hb) hxb k hk
  calc
    _ ≤ J*(N:ℝ)^η*((r+u)/r)^k*(I+r^(3-2:ℝ)) + A*(G*r^(3-2:ℝ))+ A*(G*r^(3-2:ℝ))+
          ((N:ℝ)^η*F+G)*r^(3-2:ℝ) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (HK₀.2 k hk) hd₁)) hd₂)) hC₀)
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
