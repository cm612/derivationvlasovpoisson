module
public import ChaosF.Section6.Proofs.GuardGamma
public import ChaosF.Section6.Proofs.GuardScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem guard_raw_corr {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hgam : F.gam s Z i j ≤ gz (-1) N) :
    ∀ t ∈ Icc s F.θ, ‖(F.corr s Z i j t).1‖ ≤ scRf N*gz (-1) N ∧
      ‖(F.corr s Z i j t).2‖ ≤ scRf N*gz (-1) N/scTau N := by
  let v := fun t => ‖(F.corr s Z i j t).1‖ + scTau N*‖(F.corr s Z i j t).2‖
  have hp := h.env.data.pad_pos
  have hder (t : ℝ) (ht : t ∈ Icc s F.θ) :=
    cap_corr_deriv s Z P Bs T pad Cf cf h i j t ⟨by linarith [h.ok.start,h.mem.1,ht.1],by linarith [h.ok.stop,ht.2]⟩
  have h1 : ContinuousOn (fun t => (F.corr s Z i j t).1) (Icc s F.θ) := fun t ht => (hder t ht).1.continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun t => (F.corr s Z i j t).2) (Icc s F.θ) := fun t ht => (hder t ht).2.continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc s F.θ) :=
    h1.norm.add ((show ContinuousOn (fun _ : ℝ => scTau N) (Icc s F.θ) from continuousOn_const).mul h2.norm)
  have hb := (isCompact_Icc.image_of_continuousOn hv).bddAbove
  intro t ht
  have hsup : v t ≤ scRf N*F.gam s Z i j := by
    unfold Pred.gam
    rw [←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    exact le_csSup hb ⟨t,ht,rfl⟩
  have hh := hsup.trans (mul_le_mul_of_nonneg_left hgam hR.le)
  unfold v at hh
  exact ⟨by linarith [show 0 ≤ scTau N*‖(F.corr s Z i j t).2‖ by positivity],
    (le_div_iff₀ hτ).mpr (by nlinarith only [hh,norm_nonneg (F.corr s Z i j t).1])⟩

theorem guards_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C*logScale N^m) S →
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → F.Selected s Zh i j → ∀ ξ : Fin N → Pos, (∀ l, ‖ξ l‖ ≤ 1) → let Z := shift Zh ξ
        F.den s Z i j=1 ∧ F.mult s Z i j=1 ∧ ∀ t ∈ Icc s F.θ, ‖(F.corr s Z i j t).1‖ ≤ scRf N*gz (-1) N ∧ ‖(F.corr s Z i j t).2‖ ≤ scRf N*gz (-1) N/scTau N := by
  obtain ⟨N₀,hsc⟩ := guards_scales Cf C m Bs
  refine ⟨N₀,?_⟩
  intro F N s hN h Zh S hS i hi j hj hij hsel ξ hξ Z
  have hprof : F.P.Ok := h.prof ▸ hP
  obtain ⟨hexp,hf,hy,hu,hL,hsmall⟩ := hsc N hN h.two
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) h.two
  have hn1 : 1 ≤ N := by omega
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hcf := h.env.data.C_pos
  have hz1 := guard_gz_pos N hn 1
  have hz2 := guard_gz_pos N hn 2
  have hz3 := guard_gz_pos N hn 3
  have hz4 := guard_gz_pos N hn 4
  have h34 := guard_gz_ge N hn1 (by norm_num : (3:ℝ) ≤ 4)
  let Λ := C*logScale N^m
  let U := (Finset.univ.erase i).erase j
  let B := fun k => F.Bw s Zh (Icc F.α F.θ) i k
  let D := fun k => F.Cw s Zh (Icc F.α F.θ) i k
  have hrows := guard_selected_rows s Zh h.two A Λ S hS i j hi hsel
  have hΛ : 0 ≤ Λ := by
    have hh : 0 ≤ ∑ k ∈ U,B k := Finset.sum_nonneg fun k _ => guard_B_nonneg (F := F) s Zh _ i k hR hτ
    have hh' := (le_div_iff₀ hz4).mp (hh.trans hrows.1)
    linarith
  have hrowB : ∑ k ∈ U,B k ≤ Λ/gz 3 N := hrows.1.trans (div_le_div_of_nonneg_left hΛ hz3 h34)
  have hrowC : ∑ k ∈ U,D k ≤ scRf N*(Λ/gz 3 N) := hrows.2
  let K₀ := max 0 (Bs 0)
  let K₁ := max 0 (Bs 1)
  have hK₀ : 0 ≤ K₀ := le_max_left _ _
  have hK₁ : 0 ≤ K₁ := le_max_left _ _
  let G := gz (-3) N + (4*K₀+500*K₁)*(Λ/gz 3 N)+2*Cf*scTau N^2
  have hG : 0 ≤ G := by unfold G; exact add_nonneg (add_nonneg (guard_gz_pos N hn (-3)).le (by positivity)) (by positivity)
  have hpartial (t : ℝ) (ht : t ∈ Icc s F.θ) : scTau N*‖(F.corr s Z i j t).2‖ ≤ scRf N*G := by
    have hh := guard_partial_impulse s Zh ξ P Bs T pad Cf cf A Λ h hprof hexp hξ S hS i j hi hR hτ hf hy hu t ht
    refine hh.trans ?_
    change scRf N*gz (-3) N + 4*K₀*(∑ k ∈ U,D k)+500*K₁*scRf N*(∑ k ∈ U,B k)+2*Cf*scRf N*scTau N^2 ≤ _
    calc
      _  ≤  scRf N*gz (-3) N + 4*K₀*(scRf N*(Λ/gz 3 N))+500*K₁*scRf N*(Λ/gz 3 N)+2*Cf*scRf N*scTau N^2 := by gcongr
      _ = _ := by unfold G; ring
  have hgam := guard_gamma_from_impulse s Z P Bs T pad Cf cf h i j G hG hR hτ hpartial
  have hbeta := (guard_beta_bound s Zh ξ P Bs T pad Cf cf h hexp hξ i j hR hτ).trans (mul_le_mul_of_nonneg_left hrowB (by norm_num : 0 ≤ (125:ℝ)))
  have hb0 : 0 ≤ F.beta s Z i j := by
    unfold Pred.beta
    exact Finset.sum_nonneg fun k _ => mul_nonneg (by unfold charge; positivity) (intervalIntegral.integral_nonneg h.mem.2 fun u _ => by positivity)
  have hbGam : F.beta s Z i j+F.gam s Z i j ≤ 2*gz (-3) N+(125+8*K₀+1000*K₁)*Λ/gz 3 N+4*Cf*scTau N^2 := by
    change F.beta s Z i j ≤ 125*(Λ/gz 3 N) at hbeta
    calc
      _  ≤  125*(Λ/gz 3 N)+2*G := add_le_add hbeta hgam
      _ = _ := by unfold G; ring
  have hden : gz 1 N*(F.beta s Z i j+F.gam s Z i j) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbGam hz1.le).trans hsmall
  have hden' : F.den s Z i j=1 := max_eq_left hden
  have hgam' : F.gam s Z i j ≤ gz (-1) N := by
    have hh : gz 1 N*F.gam s Z i j ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith : F.gam s Z i j ≤ F.beta s Z i j+F.gam s Z i j) hz1.le).trans hden
    have hq : F.gam s Z i j ≤ 1/gz 1 N := (le_div_iff₀ hz1).mpr (by simpa [mul_comm] using hh)
    have hEq : 1/gz 1 N = gz (-1) N := by have hh := guard_gz_div N hn 0 1; simpa [gz] using hh
    exact hq.trans_eq hEq
  have hsel' : F.Selected s Zh j i := fun k hkj hki => ⟨(hsel k hki hkj).2,(hsel k hki hkj).1⟩
  have hLrow (k l r : Fin N) (hselk : F.Selected s Zh k l) (hrk : r ≠ k) (hrl : r ≠ l) :
    gz 2 N*F.Lrow s Z k r ≤ 1 := by
    have hind := guard_selected_ind s Zh h.two k l r hselk hrk hrl
    have hb : F.Bw s Zh (Icc F.α F.θ) k r ≤ 1/gz 4 N := (le_div_iff₀ hz4).mpr (by simpa [mul_comm] using hind.1)
    have hc : F.Cw s Zh (Icc F.α F.θ) k r/scRf N ≤ 1/gz 4 N := (le_div_iff₀ hz4).mpr (by simpa [mul_comm] using hind.2)
    have hL' := guard_Lrow_bound s Zh ξ P Bs T pad Cf cf h hprof hexp hξ k r hR hτ hf hy hu
    have hh : F.Lrow s Z k r ≤ 2000/gz 4 N := by
      refine hL'.trans ?_
      have hh := (mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (1000:ℝ)))
      have hEq : 1000/scRf N*F.Cw s Zh (Icc F.α F.θ) k r = 1000*(F.Cw s Zh (Icc F.α F.θ) k r/scRf N) := by ring
      rw [hEq]
      exact (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (1000:ℝ))) hh).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hh hz2.le).trans hL
  refine ⟨hden',?_,guard_raw_corr s Z P Bs T pad Cf cf h i j hR hτ hgam'⟩
  unfold Pred.mult
  apply Finset.prod_eq_one
  intro k hk
  have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hkj := Finset.ne_of_mem_erase hk
  rw [hprof.χ.inner _ (hLrow i j k hsel hki hkj),hprof.χ.inner _ (hLrow j i k hsel' hkj hki),one_mul]

end ChaosF.Proofs
