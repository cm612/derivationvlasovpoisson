module

public import RieszChaos.ProofsB.Cut.SymMidMomentsSupCore
public import RieszChaos.ProofsB.Cut.SymMidJetsMean
public import RieszChaos.ProofsB.N2.N2Scales

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs Set Filter MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 710000 in
theorem cut_sym_shell_pointwise (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    {η : ℝ} (hη : 0<η) :
    ∃ A ≥ 0,∀ᶠ N : ℕ in atTop,∀ r : ℝ,0<r→∀ t∈profileTimeInterval D.T,∀ z w : Phase,
      ‖cut_sym_Q D R N r t z w‖≤
        (A*(N:ℝ)^η)*((‖position z-position w‖+‖velocity z-velocity w‖)*
          (if ‖position z-position w‖≤2*r then 2^(2:ℝ)*r^(-(2:ℝ)) else 0))+
        (A*(N:ℝ)^η)*r^(3-2:ℝ) := by
  obtain ⟨F,hF,G,hG,HM⟩ := cut_sym_shell_mean_data D R H
  let A := 1+3*(F+G)
  refine ⟨A,by unfold A; positivity,?_⟩
  filter_upwards [H.slow.2 1 η hη,eventually_ge_atTop (1:ℕ)] with N hN hn r hr t ht z w
  let S := (N:ℝ)^η
  have hS : 0≤S := by unfold S; positivity
  have hS1 : 1≤S := Real.one_le_rpow (by exact_mod_cast hn) hη.le
  let b := mthree_truncated_symbol D.χ (R N) (D.a 0)
  have hb (z : Phase) : ‖b t z‖≤S := by simpa only [norm_iteratedFDeriv_zero] using hN t ht z 0 (by omega)
  have hb1 (z : Phase) : ‖fderiv ℝ (b t) z‖≤S :=
    by simpa only [norm_iteratedFDeriv_one] using hN t ht z 1 le_rfl
  have hbc := (mthree_truncated_symbol_smooth H.symb D.hχ (R N) t ht).differentiable (by simp)
  have hlip (z w : Phase) : ‖b t z-b t w‖≤S*phaseDist z w :=
    ((convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>hbc x) (fun x _=>hb1 x) (mem_univ w) (mem_univ z)).trans
      (mul_le_mul_of_nonneg_left (rk_norm_le_phaseNorm (z-w)).1 hS)
  obtain ⟨hInt,_,hFj,_,hGj,hC⟩ := HM N t ht S hS hb r hr
  let E := shellRieszField 2 D.χ r D.g t
  let Gm := cut_symbol_marginal_field 2 D.χ r D.g b t
  let C := cut_mark_shell_constant 2 D.χ r D.g b t
  let K := shellRieszKernel 2 D.χ r
  let B := r^(3-2:ℝ)
  let V := ‖position z-position w‖+‖velocity z-velocity w‖
  let I := if ‖position z-position w‖≤2*r then 2^(2:ℝ)*r^(-(2:ℝ)) else 0
  have hI : 0≤I := by unfold I; split <;> positivity
  have hV : 0≤V := by unfold V; positivity
  have hB : 0≤B := by unfold B; positivity
  have hE (x : Pos) : ‖E x‖≤F*B := by simpa using hFj 0 (by omega) x
  have hGm (x : Pos) : ‖Gm x‖≤G*B := by simpa using hGj 0 (by omega) x
  have hK : ‖K (position z-position w)‖≤I := shl_shell_kernel_le (by norm_num : (0:ℝ)<2) D.hχ hr _
  have hraw : ‖⟪b t z-b t w,K (position z-position w)⟫_ℝ‖≤S*V*I :=
    (norm_inner_le_norm _ _).trans (mul_le_mul
      ((hlip z w).trans (mul_le_mul_of_nonneg_left (shl_phaseDist_le z w) hS))
      hK (norm_nonneg _) (mul_nonneg hS hV))
  have hF₁ (v : Phase) : ‖⟪b t v,E (position v)⟫_ℝ‖≤S*(F*B) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hb v) (hE _) (norm_nonneg _) hS)
  have he : cut_sym_Q D R N r t z w =
      ⟪b t z-b t w,K (position z-position w)⟫_ℝ - ⟪b t z,E (position z)⟫_ℝ -
        ⟪b t w,E (position w)⟫_ℝ + Gm (position z) + Gm (position w) + C := by
    change cut_mark_shell 2 D.χ r D.g b t z w=_
    rw [cut_mark_shell_eq 2 D.χ r D.g b t (fun x=>(hInt x).1) (fun x=>(hInt x).2.1)]
    unfold cut_mark_add cut_mark_shell_field mthree_raw_symbol_shell
    dsimp only
    rw [(hInt (position z)).2.2,(hInt (position w)).2.2]
    rfl
  rw [he]
  have hA : 1≤A := by unfold A; linarith
  have hconst : 2*(S*(F*B))+2*(G*B)+(S*F+G)*B ≤ (A*S)*B := by
    have hf : 3*(S*F)+3*G ≤ A*S := by unfold A; nlinarith [mul_nonneg hG (sub_nonneg.mpr hS1)]
    exact (show _ = (3*(S*F)+3*G)*B by ring).le.trans (mul_le_mul_of_nonneg_right hf hB)
  calc
    _ ≤ S*V*I+S*(F*B)+S*(F*B)+G*B+G*B+(S*F+G)*B :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add hraw (hF₁ z))) (hF₁ w))) (hGm _))) (hGm _))) hC)
    _ = S*(V*I)+(2*(S*(F*B))+2*(G*B)+(S*F+G)*B) := by ring
    _ ≤ A*S*(V*I)+(A*S)*B :=
      add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hS hA) (mul_nonneg hV hI)) hconst

set_option maxHeartbeats 580000 in
theorem cut_sym_primitive_sup (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-(2:ℝ)) {η : ℝ} (hη : 0<η) :
    ∃ C ≥ 0,∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,∀ i j,
      |cut_sym_p D R N ((sc z).r N) ((sc z).h N) s i j|≤
        C*(N:ℝ)^η*((sc z).r N)^(-1+(sc z).d) := by
  obtain ⟨A,hA,HA⟩ := cut_sym_shell_pointwise D R H hη
  obtain ⟨Λ,hΛ,Hlip⟩ := shl_field_lip H.base
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  let h₀ := min (1/4:ℝ) (1/(8*(Λ+1)))
  have hh₀ : 0<h₀ := by unfold h₀; positivity
  have HS := eventually_mul_rpow_neg_le hsc.delta_pos hCh hh₀
  refine ⟨(27*2^(2:ℝ)+1)*A,by positivity,?_⟩
  filter_upwards [HA,Hh,HS,hsc.r_le_h,hsc.positive_lengths] with N ha hh hsmall hrh hp z hz s hs i j
  let a := sc z
  have hsmall' : a.h N≤h₀ := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans
    (by simpa using hsmall)
  have h := cut_sym_primitive_sup_of_pointwise (cut_sym_Q D R N) (by norm_num : (1:ℝ)<2) le_rfl
    (hsc.d_nonneg z hz) (hdα z hz) (hsc.d_lt_half z hz) H.frame hΛ
    (show 0≤A*(N:ℝ)^η by positivity) Hlip ha _ _ s (hp z hz).1 (hrh z hz) hsmall' hs i j
  exact h.trans_eq (by ring)

end RieszChaos.ProofsB
